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

## Later change 1 (2026-12-09, morning): team setups redesigned after METR; one scoring clarification

Made before any new team run. One 250k-token all-Claude test of the old swarm design was started on 2026-12-08 and
stopped in round 1, and a short test of the new setups on kissing number 11 (tag `peer-test`); neither is used.
Solo Gemini had 9 of 16 runs finished (all 8 puzzles and Erdős #966; two Lean runs in progress); its results were
seen before this change, and it isn't affected by it.

**Why.** METR's swarm experiments (Q4 2026 capability update, Appendix J) use identical agents on a shared board
with no leader and no assigned roles, compared with best-of-k (k copies of the single agent working alone at the
same total tokens). They dropped a self-appointed coordinator because it became a bottleneck. Our first-pass teams
were a different design: five specialist roles, a coordinator handing out assignments each round, and mixed models.
Testing only that design would make a negative result a verdict on our design rather than on teams.

**Setups now.** The all-Claude rows of the table above are replaced. Team setups form a 2 × 2 of design × models:

| Setup | Agents | Models | Runs |
|---|---|---|---|
| solo-codex, solo-claude, solo-gemini | 1 | as above | as above |
| designed-mixed (data tag `swarm`) | 5 specialist roles on one board (round 1 apart) plus a coordinator | 3 Claude, 2 Codex, Claude coordinator | first pass |
| designed-mixed, apart (`independent`) | the same 5 roles, no shared board | 3 Claude, 2 Codex | first pass |
| designed-claude | as designed-mixed | all Claude, Claude coordinator | new |
| leaderless-claude | 5 identical agents on one board from the start, no coordinator, no roles | all Claude | new |
| leaderless-mixed | as leaderless-claude | 3 Claude, 2 Codex (alternating) | new |

The designed setups use the first-pass roles and prompts unchanged (xref `--arm swarm`, with `--team-engine claude`
for designed-claude). Leaderless agents get the solo agent's task plus one paragraph: there are five agents with
identical instructions, no leader and no roles; post a short plan first so others can pick something different;
don't appoint a coordinator (`--arm leaderless --team-engine claude|mixed`). Agents are named ash, birch, cedar,
maple, oak rather than numbered (METR found numbering encouraged a hierarchy). Study file
`bench/studies/study1-teams2.json`, two runs at a time as in the first pass.

**Possible later addition, not decided:** best-of-5-claude and best-of-5-mixed (5 copies of the solo agent, each
alone; `--arm best-of`), the matched controls for the two leaderless setups. If they are run, it will be recorded
here as a later change before they start. Until then, whether a leaderless team's board helped can't be separated
from the effect of splitting the budget five ways, and the write-up will say so.

**Comparisons now.**

1. designed-mixed vs designed-mixed, apart: does the board plus coordinator help specialists? (first pass, re-scored)
2. designed-claude vs designed-mixed, and leaderless-claude vs leaderless-mixed: does mixing model families help?
3. designed-claude vs leaderless-claude, and designed-mixed vs leaderless-mixed: roles and a coordinator, or neither?
4. each solo setup vs each team: does splitting the budget across a team help at all?
5. solo-gemini: reported alongside the other solos; no prediction.

**Predictions now.** P1 and P2 stand, applied to both designs (mixed teams beat all-Claude teams; all-Claude teams'
agents end on more similar answers). P3 becomes: agents' answers become more similar over the run in teams that share
a board than in designed-mixed, apart (round 1 vs last round within budget; leaderless agents share the board from
round 1). New prediction P4, from the first pass and METR: no team setup shows a clear advantage over the best solo
setup (comparison 4).

**Scoring clarification.** "Fewer tokens to the passing proof" means the run's tokens at the end of the round in
which the passing proof was posted, not at the end of the run. (In 7 first-pass runs the check was still queued when
the turn that posted the proof timed out, so the runner noticed the pass one round later.) A proof counts as solved
only if that round ended within 1M tokens. This applies to every run. On first-pass data it changes one head-to-head
(Erdős #818, solo-codex vs designed-mixed, apart) and none between the two designed-mixed setups.

## Later change 2 (2026-12-09, about 12:20 PM): all-Claude team setups dropped

Made before any valid run of the setups it affects. The designed-claude and leaderless-claude runs started this
morning were all set aside: at 9:39 AM the Claude plan's 5-hour limit was reached, the runner didn't recognize Claude
Code's new limit message ("You've hit your 5-hour limit · resets …"), and Claude turns counted as failures instead of
waiting. The runner now recognizes the message and waits for the stated reset. None of those runs is used; they are
tagged `study1-cancelled` with their logs in `bench/logs/study1/cancelled/`.

**Why dropped.** Two all-Claude teams used up the 5-hour window in about an hour, so the 32 all-Claude runs would
have taken well over a week of plan windows. Decided by me to keep the benchmark to about a week.

**Setups now (5 in the main comparison):** solo-codex, solo-claude, solo-gemini, designed-mixed (first-pass `swarm`)
and leaderless-mixed (5 identical agents, 3 Claude and 2 Codex, one board from the start, no coordinator; study file
`bench/studies/study1-teams2.json`). The first-pass designed-mixed, apart runs (`independent`) are kept and reported
as a secondary control for the designed team, not in the main comparison.

**Comparisons now.**

1. Each team setup vs each solo setup: does splitting the budget across a team help at all?
2. leaderless-mixed vs designed-mixed: roles and a coordinator, or neither? Same models, same budget.
3. Secondary: designed-mixed vs designed-mixed, apart (first pass, re-scored).
4. The three solo setups reported side by side; no prediction.

**Predictions now.** P1 and P2 (mixed vs all-Claude teams) are withdrawn: there are no all-Claude teams. P3:
agents' answers become more similar over the run in leaderless-mixed than in designed-mixed, apart (round 1 vs last
round within budget). P4 stands: no team setup shows a clear advantage over the best solo setup.

**Not tested, and said so in the write-up:** whether a leaderless board beats the same agents working apart
(that needs best-of-5 controls), and whether mixing model families helps.

## Later change 3 (2026-12-09, about 4:30 PM): best-of-5 control for the self-organized team; names

Made before any run of the setup it adds. Four of the 16 self-organized (leaderless-mixed) runs had finished and two
were running; their results had been seen.

**Names.** In the write-up, designed-mixed is the **protocol team** and leaderless-mixed the **self-organized team**
(Paradigm3's terms), and designed-mixed, apart (`independent`) is **best of 5 specialists** (METR's best-of-k control,
with the protocol team's five roles).

**Added setup: best of 5 independents** (`best-of-mixed`; xref `--arm best-of --team-engine mixed`): five copies of
the solo agent, three Claude and two Codex (the self-organized team's mix), each working alone with no board, sharing
one 1M-token budget; the score is the best answer any of them found, and an Erdős problem counts as solved if any
one's proof passed within budget. Same conditions as every other run. Study file `bench/studies/study1-bestof.json`,
two runs at a time, started after the self-organized runs finish so both use the Lean checker under the same load.
`--max-wait-hours 170` so a weekly plan limit pauses runs instead of failing them.

**Comparisons now.**

1. Each team setup vs each solo setup.
2. Self-organized team vs protocol team.
3. Does the board help? Self-organized team vs best of 5 independents, and protocol team (board plus coordinator) vs
   best of 5 specialists. Same scoring and the same test for a clear difference.
4. The three solo setups side by side; no prediction.

**Predictions.** P3 now compares answer similarity in the self-organized team with best of 5 independents (the same
agents without a board) rather than with best of 5 specialists. P4 stands. New, P5: neither team shows a clear
advantage over its best-of-5 control (comparison 3).

## Later change 4 (2026-12-12): an extra solo Codex run on GPT-6.3-Astra

Exploratory, added after every pre-registered run had finished. One extra setup, solo Codex on GPT-6.3-Astra at high
effort, runs on the same 16 problems with the same rules, budget, and blind settings as solo Codex on GPT-6.2-Astra
(study file `bench/studies/codex63.json`, data tag `codex63`). It is not one of the pre-registered comparisons and
changes none of them. It is reported separately, as a newer-model check on the best single agent: GPT-6.3-Astra came out after
all the runs had finished. Guess before any results: it does better than solo Codex on GPT-6.2-Astra.
