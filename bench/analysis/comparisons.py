"""Generate the nine pairwise comparisons in the post from the saved run scores."""
import json
from math import comb
from pathlib import Path

results = Path(__file__).resolve().parents[1] / "results"
rows = json.loads((results / "study1.json").read_text())["rows"]
labels = {"solo-codex": "Solo Codex", "solo-claude": "Solo Claude", "solo-gemini": "Solo Gemini",
          "swarm": "Protocol team", "leaderless-mixed": "Self-organized team",
          "independent": "Best of 5 specialists", "best-of-mixed": "Best of 5 independents"}
teams = ["swarm", "leaderless-mixed"]
pairs = [(team, solo) for team in teams for solo in labels if solo.startswith("solo-")]
pairs += [("leaderless-mixed", "swarm"), ("swarm", "independent"), ("leaderless-mixed", "best-of-mixed")]


def rank(row):
    # Puzzle scores already account for whether bigger or smaller is better.
    # For two passing proofs, prefer the one that used fewer tokens.
    score, = row["values"]
    if row["problem"].startswith("sb-") or not score:
        return score, 0
    return score, -row["speed"][0]


scores = {(r["problem"], r["setup"]): rank(r) for r in rows}
problems = {r["problem"] for r in rows}
print("# Head-to-head results\n")
print("Each row compares the first setup with the second across 16 problems. "
      "The two-sided sign test excludes ties. See [the scoring rules](../../PREREG.md).\n")
print("| First setup | Second setup | Wins | Losses | Ties | p |")
print("|---|---|---:|---:|---:|---:|")
for a, b in pairs:
    wins = sum(scores[q, a] > scores[q, b] for q in problems)
    losses = sum(scores[q, a] < scores[q, b] for q in problems)
    n = wins + losses
    p = min(1, 2 * sum(comb(n, i) for i in range(min(wins, losses) + 1)) / 2**n)
    print(f"| {labels[a]} | {labels[b]} | {wins} | {losses} | {len(problems)-n} | {p:.4f} |")
