#!/usr/bin/env python3
"""Time to the result, in working minutes (descriptive; not a pre-registered measure).

Puzzles: from the start of the run to the first submission of the answer that counted (the best answer as of the last
round within the 1M budget). Erdős: to the first passing Lean proof, for proofs within budget. Waits for plan limits
are taken out using the run logs. Uses archived submissions and proof timestamps only.
"""
import json, os, re, statistics
from datetime import datetime
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LABEL = {"solo-codex": "Solo Codex", "solo-claude": "Solo Claude", "solo-gemini": "Solo Gemini", "swarm": "Protocol team",
         "leaderless-mixed": "Self-organized team", "independent": "Best of 5 specialists", "best-of-mixed": "Best of 5 independents"}
T = lambda s: datetime.fromisoformat(s.replace("Z", "+00:00"))


def paused_before(problem, setup, rnd):
    """Plan-limit waits in rounds before `rnd`, from the run log (the longest wait per round, as in export-site.ts)."""
    f = os.path.join(ROOT, "bench", "logs", "study1", f"{problem}__{setup}__r1.log")
    if not os.path.exists(f): return 0
    total, cur, best = 0, 0, 0
    for line in open(f):
        m = re.match(r"^round (\d+)", line)
        if m:
            if cur and cur < rnd: total += best
            cur, best = int(m.group(1)), 0
        w = re.match(r"^\s+(\S+): waiting (\d+) min", line)
        if w: best = max(best, int(w.group(2)))
    if cur and cur < rnd: total += best
    return total


def main():
    results = ROOT / "bench/results"
    runs = json.loads((results / "study1.json").read_text())["runs"]
    proofs = json.loads((results / "proof-audit-study1.json").read_text())["proofs"]
    puzzles = json.loads((ROOT / "bench/answers/study1/puzzles.json").read_text())
    figures = json.loads((results / "site-data.js").read_text().split("window.SB = ")[1].strip().rstrip(";"))
    minutes = {r["id"]: r["minutes"] for r in figures["runs"]}
    submitted = {p["run"]: (p["posted_at"], p["round"], None) for p in proofs if p["first_in_run"] and p["within_budget"]}
    submitted.update({p["run"]: (p["submitted"], p["round"], p["score"]) for p in puzzles})
    res = {}
    for r in runs:
        q, s = r["question_id"], r["config"]["setup"]
        if r["id"] not in submitted:
            continue
        posted, rnd, score = submitted[r["id"]]
        t = T(posted)
        mins = (t - T(r["started_at"])).total_seconds() / 60 - paused_before(q, s, rnd)
        # A wait inside the answer's own round can't be placed before or after it; cap at the run's working time.
        mins = min(mins, minutes[r["id"]])
        res[(q, s)] = {"min": mins, "score": score}

    L = ["# Time to the result (first pass)", "", "Made by `bench/analysis/speed.py`. Descriptive only: speed wasn't pre-registered, and runs were limited by tokens and a 4-hour cap, not by time.", "",
         "| Setup | Puzzles: median minutes to the answer that counted | Erdős: median minutes to a proof within budget |", "|---|---|---|"]
    for s in LABEL:
        pm = [v["min"] for (q, ss), v in res.items() if ss == s and q.startswith("sb-")]
        lm = [v["min"] for (q, ss), v in res.items() if ss == s and not q.startswith("sb-")]
        L.append(f"| {LABEL[s]} | {statistics.median(pm):.0f} (n={len(pm)}) | {statistics.median(lm):.0f} (n={len(lm)}) |")
    L += ["", "## Same result, who got there first", "", "Pairs where both setups reached the same puzzle answer, or both proved the same Erdős problem within budget.", "",
          "| Team | vs | Puzzles: team first–other first | Erdős: team first–other first |", "|---|---|---|---|"]
    for a in ("swarm", "leaderless-mixed"):
        for b in ("solo-codex", "solo-claude", "solo-gemini", "independent" if a == "swarm" else "best-of-mixed"):
            cnt = {"p": [0, 0], "e": [0, 0]}
            for (q, s), v in res.items():
                if s != a or (q, b) not in res: continue
                u = res[(q, b)]
                if q.startswith("sb-") and v["score"] != u["score"]: continue
                k = "p" if q.startswith("sb-") else "e"
                cnt[k][0 if v["min"] < u["min"] else 1] += 1
            L.append(f"| {LABEL[a]} | {LABEL[b]} | {cnt['p'][0]}–{cnt['p'][1]} | {cnt['e'][0]}–{cnt['e'][1]} |")
    print("\n".join(L))


if __name__ == "__main__":
    main()
