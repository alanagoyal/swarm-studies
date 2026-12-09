# SwarmBench: rules and predictions, written before the remaining runs

Written 2026-12-08 at about 9:45 PM, before any all-Claude team run and while solo Gemini is partway through (2 of
its 16 runs finished, cap set 9 and Schur 6; 2 more running). Everything below is fixed for the rest of the benchmark. Anything decided later is marked
as a later change, with the date and the reason.

## Question

On hard math problems with an automatic checker and an equal token budget, does a team of agents do better than one
agent? Does a shared board with a coordinator (a "swarm") do better than the same agents working separately? And if
teams don't help, is part of the reason that the agents are too alike?

## Setups (7), one run each on every problem

| Setup | Agents | Models |
|---|---|---|
| solo-codex | 1 | GPT-6.2-Astra (Codex CLI), high effort |
| solo-claude | 1 | Claude Opus 5.5 (Claude Code), high effort |
| solo-gemini | 1 | Gemini 4 Neon (Antigravity CLI), `gemini-4-neon-high` |
| independent | 5 roles, no shared board | mixed: 3 Claude, 2 Codex |
| swarm | the same 5 roles on one shared board, plus a coordinator | mixed: 3 Claude, 2 Codex, Claude coordinator |
| independent-claude | 5 roles, no shared board | all Claude |
| swarm-claude | 5 roles on one board, plus a coordinator | all Claude, Claude coordinator |

The roles, prompts and briefs are the same in mixed and all-Claude teams; only the model behind each role changes
(xref runner flag `--team-engine claude`).

## Problems (16)

8 puzzles (cap set 9, Schur 6, snake-in-the-box 9, covering C(15,6,4), kissing number 11, degree–diameter (6,3),
constant-weight code A(23,6,10), degree–diameter (5,3)) and 8 Erdős problems with Lean statements (#966, #639, #753,
#818, #948, #1008, #1098, #1090). List and records: `bench/studies/study1.json`, `problems/SHORTLIST.md`.

## Conditions (same for every run)

- 1,000,000 tokens and 4 hours per run, whichever comes first; 30-minute turns; up to 100 rounds.
- Tokens = new input + output for every model call; cached input excluded; reasoning included.
- No web access; the problem is shown without its name or source (blind); agents may run Python in a sandbox and use
  the checkers as often as they like.
- Plan-limit waits pause the clock.
- Each provider's middle subscription plan; no API billing.

## Scoring (fixed now)

- **Puzzles:** gap closed g = (s − s₀)/(s* − s₀), where s is the best valid answer at the end of the last round that
  finished within 1M tokens, s₀ our naive baseline, s* the published record.
- **Erdős problems:** solved = a Lean proof of the exact statement (or its negation) passed the checker **within
  1M tokens**. *Change from the first pass:* proofs that passed only in the round that took a run over budget no
  longer count. This applies to every run, including first-pass runs already finished, and is decided before seeing
  the remaining runs.
- **Head-to-head on a problem:** puzzles, higher g wins, equal g ties; Erdős, solved beats unsolved, and if both
  solved, fewer tokens to the passing proof wins; both unsolved is a tie.

## Comparisons and what counts as a clear difference

Every comparison is a count of problem-by-problem wins, losses and ties over the 16 problems. A difference is called
**clear** only if a two-sided sign test over the non-tied problems gives p < 0.05 (for example 12–2 or 11–1).
Otherwise it's reported as **no clear difference**, with the counts. A single problem's result is never called
meaningful on its own.

1. swarm vs independent (mixed): does the shared board help? (first-pass result, re-scored under the rule above)
2. swarm-claude vs independent-claude: does the shared board help within one model family?
3. independent vs independent-claude, and swarm vs swarm-claude: does mixing model families help?
4. each solo setup vs each team: does splitting the budget across a team help at all?
5. solo-gemini: reported alongside the other solos; no prediction.

## Predictions (the "too alike" explanation)

If teams are held back because their agents think alike:

- P1. Mixed teams beat all-Claude teams (comparison 3), in both the independent and the swarm form.
- P2. Agents in all-Claude teams end on more similar answers than agents in mixed teams (similarity measure below).
- P3. In swarms, agents' answers become more similar after round 1 (when they first see the board) than in the
  independent teams over the same rounds.

If P1 fails clearly in the other direction, or P2/P3 show no difference, the write-up says the explanation isn't
supported.

## Similarity measure (puzzles)

For each team run and each round: take each agent's best valid answer so far. Report (a) the number of distinct
scores among the agents, (b) the share of agent pairs with exactly the same answer (after putting the answer in a
canonical form for that puzzle, e.g. sorted), and (c) the mean overlap between pairs of answers (shared elements ÷
all elements) where answers are sets. Compare round 1 with the last round within budget.

## Other checks before writing up

- **Proof audit:** every passing Lean proof is re-checked for placeholders (`sorry`, `admit`), new axioms,
  `native_decide`/`ofReduceBool`, `implemented_by`, `unsafe` or `opaque` definitions, and that the proved statement
  is the given one.
- **Memory check:** the agents' constructions matching the 2026 records (kissing number 604; degree–diameter (5,3)
  76) are compared with the published ones (same object up to symmetry, or a different one).

## Known issues, disclosed up front

- First-pass Codex runs charged turns cut off at 30 minutes an estimated 3,200 tokens a minute; measured re-runs
  suggest this ran about 30% high. All later runs count Codex tokens exactly.
- Two first-pass team runs on Erdős #966 were hit by a checker bug and re-run after the fix; the originals are kept
  and disclosed.
- One run per setup per problem. Close results on a single problem can be luck.
- Problems were chosen so one model turn couldn't solve them but a full budget might; harder problems mostly score
  zero for everyone.
- Up to four runs share one Mac at a time (two Lean checks at once), so checker queues and machine load vary between
  runs.
