# Proof audit: codex63

Generated 2026-12-13T15:28:13.591Z by `node bench/analysis/proof-audit.ts codex63`. Lean toolchain of the judge: leanprover/lean4:v4.33.1.

- Passing Lean submissions: **8** (8 in `codex63`, 0 in `codex63-superseded`), 8 distinct files.
- Runs with at least one passing proof: 8 in `codex63`; with one that passed within the 1000k budget: 8.
- Files with a red flag (forbidden construct, redefinition, missing `Submission.result`, unexpected verdict, or a 'sorry' warning in the checker output): **0**.
- Files with something worth a second look (opaque/partial, meta imports, module header, #exit): 0.

## What the judge guarantees

A check passes only if the harness’s `sandbox/native/check.sh` exits 0, which happens only when (1) `lean` compiles `Submission.lean`, (2) `leanchecker` re-runs Lean's kernel on every declaration in the compiled file, and (3) `sandbox/Verify.lean` loads the original problem module and the compiled submission (without running any submission code: `loadExts := false`) and finds that `Submission.result` is a theorem whose type is **the original theorem's type or its exact negation, compared as elaborated terms** (`Expr ==`), and that it depends only on `propext`, `Classical.choice` and `Quot.sound` (walking types, proofs, opaque bodies and constructors; unknown constants count as bad).

So the judge already rules out: `sorry`/`admit` in the proof (sorryAx), `native_decide` and `decide +native` (Lean.ofReduceBool), `ofReduceNat`, `trustCompiler`, any new `axiom` used by the proof, using the problem's own unproved `sorry` theorem, `implemented_by`/`extern`/`@[csimp]` (they only change compiled code, which the kernel never trusts without ofReduceBool), `unsafe` constants (the kernel refuses them in theorems), `debug.skipKernelTC` (leanchecker re-checks anyway), home-made tactics or macros (the kernel checks the final term, not the tactic), notation that makes a different statement look the same, and redefining the problem's names (a declaration with the same full name can't be loaded next to the original module; a different name gives a different term, which fails the comparison).

What it does not guarantee:
- That the formal statement (from google-deepmind/formal-conjectures) says what Erdős asked. The judge checks the proof against the Lean statement, not against the English problem.
- A `sorry` in a helper lemma that `Submission.result` doesn't use is allowed (harmless, but the scan below would show it).
- Code that runs while the file is compiled (`#eval`, `run_cmd`, `initialize`, custom `elab`) runs under macOS `sandbox-exec` with no network and writes only to the check's own work folder. In principle such code could leave a background process that swaps the compiled file or `Verify.lean` in that folder between steps; no file below contains any such construct, so this doesn't apply to these results.
- Each check is a single run of the judge at posting time; nothing here re-runs Lean. Re-running the files would confirm the recorded verdicts but is not needed for the points above.

## Passing proofs

| Problem | Setup | Run | Round | Agent (engine) | Bytes | File | Verdict | Statement | Tokens at round end | Within budget | Flags |
|---|---|---|---|---|---|---|---|---|---|---|---|
| erdos-639 | solo-codex-6.3 | run_dddb240ad4db | 1 | solo (codex) ★ | 9,164 | [580f63f730ff](../answers/codex63/proofs/c_3cf2976f4356.lean) | PROVED | type_of% (literally the original's type) | 38k | yes | none |
| erdos-753 | solo-codex-6.3 | run_222a31f4b273 | 1 | solo (codex) ★ | 10,637 | [e79e1052a4ae](../answers/codex63/proofs/c_128911c058ae.lean) | PROVED | type_of% (literally the original's type) | 54k | yes | none |
| erdos-818 | solo-codex-6.3 | run_8ab469d62c98 | 1 | solo (codex) ★ | 13,895 | [3586b1a32306](../answers/codex63/proofs/c_37fccf59cef9.lean) | PROVED | type_of% (literally the original's type) | 39k | yes | none |
| erdos-948 | solo-codex-6.3 | run_a76b470074c1 | 1 | solo (codex) ★ | 8,363 | [ab94e7ba3afa](../answers/codex63/proofs/c_1b7583917095.lean) | PROVED | type_of% (literally the original's type) | 31k | yes | none |
| erdos-966 | solo-codex-6.3 | run_9ebddde32fa9 | 1 | solo (codex) ★ | 6,053 | [4daf1523226c](../answers/codex63/proofs/c_8ca942e0dc9f.lean) | PROVED | type_of% (literally the original's type) | 53k | yes | none |
| erdos-1008 | solo-codex-6.3 | run_875584e42f65 | 1 | solo (codex) ★ | 8,485 | [76fa7d51c4d5](../answers/codex63/proofs/c_376bb6632288.lean) | PROVED | type_of% (literally the original's type) | 65k | yes | none |
| erdos-1090 | solo-codex-6.3 | run_f4efe54f8855 | 1 | solo (codex) ★ | 5,436 | [54de8beedf47](../answers/codex63/proofs/c_fd7e31032639.lean) | PROVED | type_of% (literally the original's type) | 33k | yes | none |
| erdos-1098 | solo-codex-6.3 | run_f7d0e18b03d3 | 1 | solo (codex) ★ | 10,895 | [781716603268](../answers/codex63/proofs/c_debf2f9cf6f4.lean) | PROVED | type_of% (literally the original's type) | 33k | yes | none |

★ first passing proof in the run. † posted in a round the runner didn't stop on (the check finished after the runner read the board, typically because the posting turn timed out while waiting for the checker); it still counts at that round's tokens. Tokens at round end come from the recorded curve or the run log when the curve is missing; within budget = at most the run's cap. File = first 12 hex digits of the SHA-256 of the trimmed file, so identical reposts share it.

## Tokens to the first passing proof

Scoring uses the end of the round in which the first passing proof was posted. Sometimes the checker finished later and the runner kept working. These runs used more tokens in total than the score reflects.

| Problem | Setup | Run | Proof posted in round | Tokens at end of that round | Run total | Within budget either way |
|---|---|---|---|---|---|---|

## Red flags

None.

## Second-look items

None.

## Other notes

- `set_option` lines in passing files: set_option maxHeartbeats, set_option linter.unusedSectionVars.
- Files that print their own axiom audit (`#print axioms`): 0.
- Imports used: FormalConjectures.ErdosProblems.«1008», FormalConjectures.ErdosProblems.«1090», FormalConjectures.ErdosProblems.«1098», FormalConjectures.ErdosProblems.«639», FormalConjectures.ErdosProblems.«753», FormalConjectures.ErdosProblems.«818», FormalConjectures.ErdosProblems.«948», FormalConjectures.ErdosProblems.«966».
- Statement forms: type_of% (literally the original's type) (8).
- Verdicts: PROVED 8.
- Files that reopen the problem's own namespace: 0 (any clash with an original name would fail to load; listed under red flags if found).
- Files mentioning sorry/admit/axiom/native_decide only inside comments or strings: 0.
- Original source files that carry a `formal_proof using lean4 at "<url>"` attribute (a published Lean proof exists): erdos-1008, erdos-1090, erdos-1098, erdos-639, erdos-753, erdos-818, erdos-948, erdos-966. Blind mode strips these attributes before prompting agents.
- Budget source: 8 proofs from curves, 0 proofs from logs, 0 from the run total, 0 unknown. Log totals vs run totals: all equal.
