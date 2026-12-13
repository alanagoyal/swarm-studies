#!/usr/bin/env python3
"""Answer sameness in team runs (PREREG.md, "Similarity measure (puzzles)" and prediction P3).

For each team run and each round: take each agent's best valid answer so far, then report
  (a) the number of distinct scores among the agents,
  (b) the share of agent pairs with exactly the same answer, after putting it in a canonical form,
  (c) the mean overlap between pairs of answers (shared elements / all elements).
Round 1 is compared with the last round that finished within the 1M budget.

Input: bench/analysis/sameness/runs/<problem>__<setup>.json, saved from the harness server's
GET /api/runs/<id>/submissions?all=1 (each agent's best valid answer per round, with the answer itself).
Prints the table archived in bench/results/sameness-study1.md.
"""
import json, math, os, sys
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
RUNS = os.path.join(HERE, "sameness", "runs")
BUDGET = 1_000_000
SETUPS = {"leaderless-mixed": "Self-organized team", "best-of-mixed": "Best of 5 independents",
          "swarm": "Protocol team", "independent": "Best of 5 specialists"}
PAIRS = [("leaderless-mixed", "best-of-mixed"), ("swarm", "independent")]  # P3 first, then the protocol team for comparison


def coord(c):
    if isinstance(c, list): return c[0] + c[1] * math.sqrt(2)
    return float(c)


def elements(problem, ans):
    """The answer as a set of elements, in a form where equal answers compare equal."""
    if problem == "cap-set-9": return frozenset(ans["vectors"])
    if problem == "cw-code-23-6-10": return frozenset(ans["words"])
    if problem == "snake-in-box-9": return frozenset(ans["path"])  # the corners the path visits
    if problem == "covering-15-6-4": return frozenset(tuple(sorted(b)) for b in ans["blocks"])
    if problem.startswith("degree-diameter"): return frozenset(tuple(sorted(e)) for e in ans["edges"])  # vertex labels as given
    if problem == "schur-6": return frozenset(frozenset(p) for p in ans["parts"] if p)  # colour names don't matter
    if problem == "kissing-11":  # direction of each vector, so scaling doesn't matter
        out = set()
        for v in ans["vectors"]:
            x = [coord(c) for c in v]; n = math.sqrt(sum(t * t for t in x)) or 1
            out.add(tuple(round(t / n, 6) for t in x))
        return frozenset(out)
    raise ValueError(problem)


def snake_key(ans):  # a snake is a path: the same corners in a different order is a different answer
    return tuple(ans["path"])


def measure(problem, answers):
    """answers: {agent: (score, candidate JSON)} for agents that have a valid answer."""
    agents = sorted(answers)
    scores = {answers[a][0] for a in agents}
    sets = {a: elements(problem, json.loads(answers[a][1])) for a in agents}
    keys = {a: (snake_key(json.loads(answers[a][1])) if problem == "snake-in-box-9" else sets[a]) for a in agents}
    pairs = list(combinations(agents, 2))
    same = sum(keys[a] == keys[b] for a, b in pairs) / len(pairs) if pairs else None
    # Schur parts are compared as whole parts, which almost never match exactly; overlap is reported for set answers only.
    over = None if problem == "schur-6" or not pairs else sum(len(sets[a] & sets[b]) / len(sets[a] | sets[b]) for a, b in pairs) / len(pairs)
    return {"agents": len(agents), "distinct": len(scores), "same": same, "overlap": over}


def run_rounds(d):
    """Rounds to compare: 1 and the last round that finished within budget."""
    curve = d.get("curve") or []
    within = [c["round"] for c in curve if c["tokens"] <= BUDGET]
    last = max(within) if within else 1
    return 1, last


def at_round(d, r):
    best = {}
    for s in sorted(d["best_per_agent_round"], key=lambda s: s["round"]):
        if s["round"] > r: continue
        cur = best.get(s["agent"])
        better = cur is None or (s["score"] > cur[0] if d["goal"] == "max" else s["score"] < cur[0])
        if better: best[s["agent"]] = (s["score"], s["candidate"])
    return best


def fmt(x, pct=False):
    if x is None: return "–"
    return f"{x * 100:.0f}%" if pct else f"{x:.2f}"


def main():
    data = {}
    for f in sorted(os.listdir(RUNS)):
        d = json.load(open(os.path.join(RUNS, f)))
        data[(d["problem"][3:], d["setup"])] = d
    problems = sorted({p for p, _ in data})
    res = {}
    for (p, s), d in data.items():
        r1, rl = run_rounds(d)
        res[(p, s)] = {"rounds": (r1, rl), "first": measure(p, at_round(d, r1)), "last": measure(p, at_round(d, rl))}

    L = ["# Answer sameness in team runs (first pass, puzzles)", "",
         "Pre-registered in `PREREG.md` (\"Similarity measure (puzzles)\", prediction P3). Made by `bench/analysis/sameness.py` "
         "from each agent's best valid answer per round (harness `GET /api/runs/<id>/submissions?all=1`).", "",
         "Per run, round 1 and the last round within the 1M budget: agents with a valid answer, distinct scores among them, "
         "share of agent pairs with exactly the same answer, and mean overlap between pairs (shared elements ÷ all elements). "
         "Canonical forms: sets of vectors, words, blocks, or edges (graph vertex labels as given, so the same graph "
         "relabelled counts as different); a snake is its sequence of corners (overlap uses the corners visited); Schur "
         "answers ignore colour names and have no overlap figure; kissing vectors are compared by direction.", ""]
    for a, b in PAIRS:
        L += [f"## {SETUPS[a]} vs {SETUPS[b]}", "",
              "| Puzzle | Setup | Rounds | Agents | Distinct scores | Same answer | Overlap |", "|---|---|---|---|---|---|---|"]
        for p in problems:
            for s in (a, b):
                x = res.get((p, s))
                if not x: continue
                f1, fl = x["first"], x["last"]
                L.append(f"| {p} | {SETUPS[s]} | 1 → {x['rounds'][1]} | {f1['agents']} → {fl['agents']} | {f1['distinct']} → {fl['distinct']} | "
                         f"{fmt(f1['same'], True)} → {fmt(fl['same'], True)} | {fmt(f1['overlap'])} → {fmt(fl['overlap'])} |")
        # P3: did answers become more alike (overlap up more, or same-answer share up more) with the board than without?
        more = fewer = tie = 0
        for p in problems:
            xa, xb = res.get((p, a)), res.get((p, b))
            if not xa or not xb: continue
            key = "overlap" if xa["first"]["overlap"] is not None else "same"
            da = (xa["last"][key] or 0) - (xa["first"][key] or 0); db = (xb["last"][key] or 0) - (xb["first"][key] or 0)
            if abs(da - db) < 1e-9: tie += 1
            elif da > db: more += 1
            else: fewer += 1
        L += ["", f"Change from round 1 to the last round within budget (overlap, or same-answer share for Schur): answers became more "
              f"alike in the {SETUPS[a].lower()} than in {SETUPS[b].lower()} on **{more}** puzzles, less alike on **{fewer}**, "
              f"and the same on **{tie}**.", ""]
    print("\n".join(L))


if __name__ == "__main__":
    sys.exit(main())
