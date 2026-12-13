# Proof audit: study1

Generated 2026-12-13T15:28:12.125Z by `node bench/analysis/proof-audit.ts study1`. Lean toolchain of the judge: leanprover/lean4:v4.33.1.

- Passing Lean submissions: **110** (103 in `study1`, 7 in `study1-superseded`), 108 distinct files.
- Runs with at least one passing proof: 52 in `study1`; with one that passed within the 1000k budget: 47.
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
| erdos-639 | best-of-mixed | run_71c99f1ab100 | 3 | maple (codex) ★ | 9,212 | [47c49f39a1a1](../answers/study1/proofs/c_af58ab86e8a8.lean) | PROVED | type_of% (literally the original's type) | 803k | yes | none |
| erdos-639 | independent | run_181891f7dba3 | 2 | prover-b (codex) ★ | 11,170 | [49f78608cd00](../answers/study1/proofs/c_b4eb7521280d.lean) | PROVED | type_of% (literally the original's type) | 412k | yes | none |
| erdos-639 | independent | run_181891f7dba3 | 2 | counterexample (codex) | 12,172 | [f2ac8b1218e1](../answers/study1/proofs/c_508f445b62c9.lean) | PROVED | type_of% (literally the original's type) | 412k | yes | none |
| erdos-639 | leaderless-mixed | run_58491bd6a2f6 | 3 | birch (codex) ★ | 9,575 | [0133f49fd2d4](../answers/study1/proofs/c_81181c1bca9f.lean) | PROVED | type_of% (literally the original's type) | 719k | yes | none |
| erdos-639 | solo-claude | run_b04ffbfdc068 | 4 | solo (claude) ★ | 14,309 | [c9594020f588](../answers/study1/proofs/c_1143eac2b6dc.lean) | PROVED | type_of% (literally the original's type) | 420k | yes | none |
| erdos-639 | solo-codex | run_0f50567287cf | 2 | solo (codex) ★ | 10,727 | [c1946356b276](../answers/study1/proofs/c_e02760dc1120.lean) | PROVED | type_of% (literally the original's type) | 134k | yes | none |
| erdos-639 | solo-gemini | run_65ec3c328fe0 | 2 | solo (gemini) ★ | 19,574 | [c4cd42d1e3c6](../answers/study1/proofs/c_fe3dd36a19fc.lean) | PROVED | type_of% (literally the original's type) | 812k | yes | none |
| erdos-639 | swarm | run_986ee6ffa40a | 1 | prover-b (codex) ★ | 9,163 | [e6c1f7294753](../answers/study1/proofs/c_3e2e2339cc9e.lean) | PROVED | type_of% (literally the original's type) | 201k | yes | none |
| erdos-753 | independent | run_a4e290f06106 | 1† | prover-b (codex) ★ | 7,146 | [80e649e65eae](../answers/study1/proofs/c_f03ac5f68bee.lean) | PROVED | type_of% (literally the original's type) | 238k | yes | none |
| erdos-753 | leaderless-mixed | run_d41e00d52fef | 4 | maple (codex) ★ | 7,617 | [cf2ffbd6c9d2](../answers/study1/proofs/c_fb95a5ace28f.lean) | PROVED | type_of% (literally the original's type) | 807k | yes | none |
| erdos-753 | leaderless-mixed | run_d41e00d52fef | 4 | birch (codex) | 7,617 | [cf2ffbd6c9d2](../answers/study1/proofs/c_78b28e21a1b7.lean) | PROVED | type_of% (literally the original's type) | 807k | yes | none |
| erdos-753 | leaderless-mixed | run_d41e00d52fef | 4 | ash (claude) | 7,661 | [ee1d80863ed1](../answers/study1/proofs/c_177a1a3f29d7.lean) | PROVED | type_of% (literally the original's type) | 807k | yes | none |
| erdos-753 | solo-claude | run_700edbe33d5f | 1 | solo (claude) ★ | 8,284 | [b394b345ace5](../answers/study1/proofs/c_3330b0c8a9d9.lean) | PROVED | type_of% (literally the original's type) | 77k | yes | none |
| erdos-753 | solo-codex | run_19aadc2ddd30 | 1 | solo (codex) ★ | 6,449 | [b18172c1e806](../answers/study1/proofs/c_662b5a3d8f3f.lean) | PROVED | type_of% (literally the original's type) | 29k | yes | none |
| erdos-753 | solo-gemini | run_a4f960203269 | 1 | solo (gemini) ★ | 21,148 | [b46ee918e4d2](../answers/study1/proofs/c_bd522d086c57.lean) | PROVED | type_of% (literally the original's type) | 237k | yes | none |
| erdos-753 | swarm | run_093e04496abf | 5 | counterexample (codex) ★ | 14,069 | [7b772c8659cf](../answers/study1/proofs/c_5a3f0bb6df01.lean) | PROVED | type_of% (literally the original's type) | 1292k | **no** | none |
| erdos-753 | swarm | run_093e04496abf | 5 | prover-b (codex) | 15,286 | [85fb37174cee](../answers/study1/proofs/c_1f1d5faeb080.lean) | PROVED | type_of% (literally the original's type) | 1292k | **no** | none |
| erdos-753 | swarm | run_093e04496abf | 5 | prover-a (claude) | 15,103 | [09a399446425](../answers/study1/proofs/c_fc080b585e01.lean) | PROVED | type_of% (literally the original's type) | 1292k | **no** | none |
| erdos-753 | swarm | run_093e04496abf | 5 | literature (claude) | 13,909 | [1429e5f7de55](../answers/study1/proofs/c_155bf00f5b9e.lean) | PROVED | type_of% (literally the original's type) | 1292k | **no** | none |
| erdos-753 | swarm | run_093e04496abf | 5 | skeptic (claude) | 13,785 | [eded066c8a9a](../answers/study1/proofs/c_25e9c236bb90.lean) | PROVED | type_of% (literally the original's type) | 1292k | **no** | none |
| erdos-818 | best-of-mixed | run_d4a68f1fb470 | 4 | maple (codex) ★ | 15,755 | [e5777799b15c](../answers/study1/proofs/c_70e8895a5c31.lean) | PROVED | type_of% (literally the original's type) | 860k | yes | none |
| erdos-818 | best-of-mixed | run_d4a68f1fb470 | 5 | maple (codex) | 16,100 | [540ae3120e36](../answers/study1/proofs/c_666b0d224372.lean) | PROVED | type_of% (literally the original's type) | 1045k | **no** | none |
| erdos-818 | independent | run_a5268abae436 | 1† | prover-a (claude) ★ | 17,592 | [e37717ac7e90](../answers/study1/proofs/c_b2ce96ead9b5.lean) | PROVED | type_of% (literally the original's type) | 148k | yes | none |
| erdos-818 | independent | run_a5268abae436 | 2 | prover-a (claude) | 18,130 | [6247bf929c1b](../answers/study1/proofs/c_9c2d0e26c874.lean) | PROVED | type_of% (literally the original's type) | 379k | yes | none |
| erdos-818 | leaderless-mixed | run_17c77670f784 | 3 | birch (codex) ★ | 21,385 | [45802bae4f03](../answers/study1/proofs/c_e9c4fd1ab639.lean) | PROVED | type_of% (literally the original's type) | 930k | yes | none |
| erdos-818 | leaderless-mixed | run_17c77670f784 | 3 | maple (codex) | 21,202 | [e17eebd822ed](../answers/study1/proofs/c_88beaaba0a45.lean) | PROVED | type_of% (literally the original's type) | 930k | yes | none |
| erdos-818 | solo-claude | run_6cfa30d75692 | 2† | solo (claude) ★ | 17,859 | [ddc48d03be47](../answers/study1/proofs/c_49d127cc6ef3.lean) | PROVED | type_of% (literally the original's type) | 103k | yes | none |
| erdos-818 | solo-claude | run_6cfa30d75692 | 3 | solo (claude) | 18,310 | [f7a9d72eebac](../answers/study1/proofs/c_2b592fa4ff4e.lean) | PROVED | type_of% (literally the original's type) | 191k | yes | none |
| erdos-818 | solo-codex | run_3b9e6a155728 | 2† | solo (codex) ★ | 14,434 | [3f2602aa989c](../answers/study1/proofs/c_a60798dc3e08.lean) | PROVED | type_of% (literally the original's type) | 192k | yes | none |
| erdos-818 | solo-codex | run_3b9e6a155728 | 3 | solo (codex) | 15,621 | [81fd6f007a1b](../answers/study1/proofs/c_c3184550c8a4.lean) | PROVED | type_of% (literally the original's type) | 228k | yes | none |
| erdos-818 | solo-gemini | run_69ecc4e79116 | 1 | solo (gemini) ★ | 25,027 | [8f616094af1d](../answers/study1/proofs/c_a8bb84aff0c4.lean) | PROVED | type_of% (literally the original's type) | 187k | yes | none |
| erdos-818 | swarm | run_f5b708a257ce | 3 | prover-b (codex) ★ | 27,257 | [7e8297a66ecd](../answers/study1/proofs/c_f6b334a80f80.lean) | PROVED | type_of% (literally the original's type) | 861k | yes | none |
| erdos-818 | swarm | run_f5b708a257ce | 3 | prover-a (claude) | 26,722 | [da22dcbc89d9](../answers/study1/proofs/c_7a3899b8a0a5.lean) | PROVED | type_of% (literally the original's type) | 861k | yes | none |
| erdos-818 | swarm | run_f5b708a257ce | 3 | skeptic (claude) | 26,870 | [c2f1277dc106](../answers/study1/proofs/c_8fdd77454586.lean) | PROVED | type_of% (literally the original's type) | 861k | yes | none |
| erdos-948 | best-of-mixed | run_651e7ea80a2a | 3† | maple (codex) ★ | 11,605 | [ebe30293503e](../answers/study1/proofs/c_a0984651dc02.lean) | PROVED | type_of% (literally the original's type) | 714k | yes | none |
| erdos-948 | best-of-mixed | run_651e7ea80a2a | 4 | birch (codex) | 10,319 | [59733003e041](../answers/study1/proofs/c_041b2715c09c.lean) | PROVED | type_of% (literally the original's type) | 938k | yes | none |
| erdos-948 | best-of-mixed | run_651e7ea80a2a | 4 | maple (codex) | 12,401 | [6e540b2ddf3e](../answers/study1/proofs/c_1ce64ef0299c.lean) | PROVED | type_of% (literally the original's type) | 938k | yes | none |
| erdos-948 | independent | run_a679481de43d | 1† | prover-b (codex) ★ | 8,985 | [3e474e739945](../answers/study1/proofs/c_738b864138a3.lean) | PROVED | type_of% (literally the original's type) | 265k | yes | none |
| erdos-948 | independent | run_a679481de43d | 2 | prover-b (codex) | 9,490 | [4758043496d8](../answers/study1/proofs/c_a234dd3966ed.lean) | PROVED | type_of% (literally the original's type) | 549k | yes | none |
| erdos-948 | independent | run_a679481de43d | 2 | prover-b (codex) | 12,517 | [efc3d1052740](../answers/study1/proofs/c_39d19b0e2bd0.lean) | PROVED | type_of% (literally the original's type) | 549k | yes | none |
| erdos-948 | leaderless-mixed | run_8a176c03d58d | 2† | oak (claude) ★ | 12,250 | [9918b8a909e0](../answers/study1/proofs/c_212e4bc958f2.lean) | PROVED | type_of% (literally the original's type) | 517k | yes | none |
| erdos-948 | leaderless-mixed | run_8a176c03d58d | 2† | maple (codex) | 12,084 | [405723bd5869](../answers/study1/proofs/c_9f8c6d9d80f1.lean) | PROVED | type_of% (literally the original's type) | 517k | yes | none |
| erdos-948 | leaderless-mixed | run_8a176c03d58d | 3 | birch (codex) | 13,670 | [df123d8fe536](../answers/study1/proofs/c_dda055769f00.lean) | PROVED | type_of% (literally the original's type) | 823k | yes | none |
| erdos-948 | leaderless-mixed | run_8a176c03d58d | 3 | maple (codex) | 11,699 | [47f095555965](../answers/study1/proofs/c_c81126b774a5.lean) | PROVED | type_of% (literally the original's type) | 823k | yes | none |
| erdos-948 | leaderless-mixed | run_8a176c03d58d | 3 | oak (claude) | 12,779 | [d529c57a71ae](../answers/study1/proofs/c_5add36bcfe77.lean) | PROVED | type_of% (literally the original's type) | 823k | yes | none |
| erdos-948 | leaderless-mixed | run_8a176c03d58d | 3 | cedar (claude) | 12,900 | [b54c43eb2195](../answers/study1/proofs/c_fe55bb0dd456.lean) | PROVED | type_of% (literally the original's type) | 823k | yes | none |
| erdos-948 | leaderless-mixed | run_8a176c03d58d | 3 | maple (codex) | 12,490 | [464b45434013](../answers/study1/proofs/c_f2503ea64c6d.lean) | PROVED | type_of% (literally the original's type) | 823k | yes | none |
| erdos-948 | solo-codex | run_675f10b082fc | 1 | solo (codex) ★ | 8,895 | [4ca46ecfc41d](../answers/study1/proofs/c_e0d5731db2aa.lean) | PROVED | type_of% (literally the original's type) | 41k | yes | none |
| erdos-948 | solo-gemini | run_bbb8d797296f | 1 | solo (gemini) ★ | 17,345 | [b2ba57245668](../answers/study1/proofs/c_3b5c1c05484d.lean) | PROVED | type_of% (literally the original's type) | 363k | yes | none |
| erdos-948 | swarm | run_b678f022e534 | 2 | prover-a (claude) ★ | 9,904 | [e0c2141ded2e](../answers/study1/proofs/c_a0285f902dc3.lean) | PROVED | type_of% (literally the original's type) | 707k | yes | none |
| erdos-948 | swarm | run_b678f022e534 | 2 | skeptic (claude) | 9,458 | [e80f77eccaf1](../answers/study1/proofs/c_e98cb26bbe3a.lean) | PROVED | type_of% (literally the original's type) | 707k | yes | none |
| erdos-966 | best-of-mixed | run_93c0d2ae8027 | 1† | birch (codex) ★ | 6,934 | [e59e68f3cd12](../answers/study1/proofs/c_dc8c57914d9c.lean) | PROVED | type_of% (literally the original's type) | 192k | yes | none |
| erdos-966 | best-of-mixed | run_93c0d2ae8027 | 1† | maple (codex) | 7,692 | [b6b5422af12f](../answers/study1/proofs/c_894acf063054.lean) | PROVED | type_of% (literally the original's type) | 192k | yes | none |
| erdos-966 | best-of-mixed | run_93c0d2ae8027 | 2 | birch (codex) | 7,282 | [0616ada734ad](../answers/study1/proofs/c_d4906489d3af.lean) | PROVED | type_of% (literally the original's type) | 335k | yes | none |
| erdos-966 | best-of-mixed | run_93c0d2ae8027 | 2 | maple (codex) | 9,953 | [51e7116cd5bb](../answers/study1/proofs/c_130c9f7cfa8c.lean) | PROVED | type_of% (literally the original's type) | 335k | yes | none |
| erdos-966 | best-of-mixed | run_93c0d2ae8027 | 2 | birch (codex) | 9,709 | [8c18c457e7d0](../answers/study1/proofs/c_92b6eb16bba3.lean) | PROVED | type_of% (literally the original's type) | 335k | yes | none |
| erdos-966 | leaderless-mixed | run_8948c83180e0 | 2 | birch (codex) ★ | 6,056 | [58f97e750164](../answers/study1/proofs/c_6710df4afe79.lean) | PROVED | type_of% (literally the original's type) | 452k | yes | none |
| erdos-966 | leaderless-mixed | run_8948c83180e0 | 2 | ash (claude) | 6,322 | [f8333d148a7f](../answers/study1/proofs/c_127aab1a72ac.lean) | PROVED | type_of% (literally the original's type) | 452k | yes | none |
| erdos-966 | leaderless-mixed | run_8948c83180e0 | 2 | cedar (claude) | 6,025 | [d5c65fcd668f](../answers/study1/proofs/c_2ae2c8351430.lean) | PROVED | type_of% (literally the original's type) | 452k | yes | none |
| erdos-966 | leaderless-mixed | run_8948c83180e0 | 2 | oak (claude) | 6,410 | [b1b1f3ab75aa](../answers/study1/proofs/c_0fa57e3731c2.lean) | PROVED | type_of% (literally the original's type) | 452k | yes | none |
| erdos-966 | solo-claude | run_9a32ddca2406 | 2 | solo (claude) ★ | 6,486 | [f439493a7831](../answers/study1/proofs/c_c7d088e81e7e.lean) | PROVED | type_of% (literally the original's type) | 148k | yes | none |
| erdos-966 | solo-codex | run_5f998cd44dac | 1 | solo (codex) ★ | 5,974 | [155c3e88c7d1](../answers/study1/proofs/c_a4fe90ba0a42.lean) | PROVED | type_of% (literally the original's type) | 87k | yes | none |
| erdos-966 | solo-gemini | run_2a47b21129e1 | 1 | solo (gemini) ★ | 9,591 | [77f23f9f040a](../answers/study1/proofs/c_01981acaa912.lean) | PROVED | type_of% (literally the original's type) | 155k | yes | none |
| erdos-966 | swarm | run_169e3bba9272 | 5 | prover-a (claude) ★ | 7,451 | [bdb56b9c7b8f](../answers/study1/proofs/c_b87759e4b519.lean) | PROVED | type_of% (literally the original's type) | 1053k | **no** | none |
| erdos-1008 | best-of-mixed | run_ef8ab54d2059 | 2 | birch (codex) ★ | 9,249 | [b6f2f30371ba](../answers/study1/proofs/c_a63170bc1d82.lean) | PROVED | type_of% (literally the original's type) | 618k | yes | none |
| erdos-1008 | best-of-mixed | run_ef8ab54d2059 | 2 | maple (codex) | 15,069 | [bff39431ea66](../answers/study1/proofs/c_73499abeefde.lean) | PROVED | type_of% (literally the original's type) | 618k | yes | none |
| erdos-1008 | independent | run_c0970981c6d3 | 1 | prover-b (codex) ★ | 8,839 | [ef8e0ea18357](../answers/study1/proofs/c_f26bbfd2a804.lean) | PROVED | type_of% (literally the original's type) | 203k | yes | none |
| erdos-1008 | leaderless-mixed | run_b52136d276fd | 4 | maple (codex) ★ | 13,134 | [f54a992eb189](../answers/study1/proofs/c_1d9f1297e586.lean) | PROVED | type_of% (literally the original's type) | 1169k | **no** | none |
| erdos-1008 | leaderless-mixed | run_b52136d276fd | 4 | birch (codex) | 15,217 | [ccf2689b1ede](../answers/study1/proofs/c_51825dbba844.lean) | PROVED | type_of% (literally the original's type) | 1169k | **no** | none |
| erdos-1008 | leaderless-mixed | run_b52136d276fd | 4 | oak (claude) | 11,886 | [56a2a44eb3ad](../answers/study1/proofs/c_e39feb91a959.lean) | PROVED | type_of% (literally the original's type) | 1169k | **no** | none |
| erdos-1008 | leaderless-mixed | run_b52136d276fd | 4 | ash (claude) | 12,854 | [da3b3244c267](../answers/study1/proofs/c_56388315cda0.lean) | PROVED | type_of% (literally the original's type) | 1169k | **no** | none |
| erdos-1008 | leaderless-mixed | run_b52136d276fd | 4 | cedar (claude) | 11,663 | [4cacebecdbb0](../answers/study1/proofs/c_a53451737054.lean) | PROVED | type_of% (literally the original's type) | 1169k | **no** | none |
| erdos-1008 | solo-claude | run_6db4f5e0b64b | 2† | solo (claude) ★ | 14,196 | [0ffd51cb80e3](../answers/study1/proofs/c_5b72a8fd8459.lean) | PROVED | type_of% (literally the original's type) | 146k | yes | none |
| erdos-1008 | solo-codex | run_a3fde78c9c37 | 1 | solo (codex) ★ | 8,190 | [27658c39324e](../answers/study1/proofs/c_a1cc188abaa3.lean) | PROVED | type_of% (literally the original's type) | 50k | yes | none |
| erdos-1008 | solo-gemini | run_6201facbc161 | 1† | solo (gemini) ★ | 24,364 | [dcc918a7cfae](../answers/study1/proofs/c_e028ed54c889.lean) | PROVED | type_of% (literally the original's type) | 332k | yes | none |
| erdos-1008 | swarm | run_fee17f2e068e | 1 | prover-b (codex) ★ | 7,668 | [ae1daa1b9072](../answers/study1/proofs/c_cd4a03419374.lean) | PROVED | type_of% (literally the original's type) | 238k | yes | none |
| erdos-1090 | best-of-mixed | run_2f16595a270b | 5 | maple (codex) ★ | 8,921 | [7f90339fafd1](../answers/study1/proofs/c_2cbfa74c8a57.lean) | PROVED | type_of% (literally the original's type) | 1251k | **no** | none |
| erdos-1090 | best-of-mixed | run_2f16595a270b | 5 | birch (codex) | 12,210 | [1981da507c8e](../answers/study1/proofs/c_2c1e7fece727.lean) | PROVED | type_of% (literally the original's type) | 1251k | **no** | none |
| erdos-1090 | best-of-mixed | run_2f16595a270b | 5 | ash (claude) | 9,913 | [31040b90e3c0](../answers/study1/proofs/c_a8b083ef9846.lean) | PROVED | type_of% (literally the original's type) | 1251k | **no** | none |
| erdos-1090 | best-of-mixed | run_2f16595a270b | 5 | oak (claude) | 11,079 | [d97f90937927](../answers/study1/proofs/c_bbb41bd434be.lean) | PROVED | type_of% (literally the original's type) | 1251k | **no** | none |
| erdos-1090 | best-of-mixed | run_2f16595a270b | 5 | cedar (claude) | 10,742 | [b833fbbd8e59](../answers/study1/proofs/c_a7e713830257.lean) | PROVED | type_of% (literally the original's type) | 1251k | **no** | none |
| erdos-1090 | independent | run_8e4081bc33ef | 5 | prover-b (codex) ★ | 8,729 | [8e995389450d](../answers/study1/proofs/c_87a9e0e03d4b.lean) | PROVED | type_of% (literally the original's type) | 1072k | **no** | none |
| erdos-1090 | independent | run_8e4081bc33ef | 5 | prover-a (claude) | 8,073 | [3c0100dc34f1](../answers/study1/proofs/c_a394ece96499.lean) | PROVED | type_of% (literally the original's type) | 1072k | **no** | none |
| erdos-1090 | independent | run_8e4081bc33ef | 5 | skeptic (claude) | 9,074 | [b130e5eeef65](../answers/study1/proofs/c_97a769139c0a.lean) | PROVED | type_of% (literally the original's type) | 1072k | **no** | none |
| erdos-1090 | independent | run_8e4081bc33ef | 5 | literature (claude) | 9,286 | [a948004c7a1b](../answers/study1/proofs/c_f371b1529cfe.lean) | PROVED | type_of% (literally the original's type) | 1072k | **no** | none |
| erdos-1090 | leaderless-mixed | run_23112b7141b4 | 1† | maple (codex) ★ | 9,531 | [6404dc6287d0](../answers/study1/proofs/c_bc531f4a916a.lean) | PROVED | type_of% (literally the original's type) | 204k | yes | none |
| erdos-1090 | leaderless-mixed | run_23112b7141b4 | 2 | birch (codex) | 9,564 | [991342809a4e](../answers/study1/proofs/c_2abc000e78e5.lean) | PROVED | type_of% (literally the original's type) | 397k | yes | none |
| erdos-1090 | leaderless-mixed | run_23112b7141b4 | 2 | maple (codex) | 10,045 | [fc0d192e4de6](../answers/study1/proofs/c_84fd1fe6e632.lean) | PROVED | type_of% (literally the original's type) | 397k | yes | none |
| erdos-1090 | leaderless-mixed | run_23112b7141b4 | 2 | ash (claude) | 9,531 | [6404dc6287d0](../answers/study1/proofs/c_c6daf027a0a0.lean) | PROVED | type_of% (literally the original's type) | 397k | yes | none |
| erdos-1090 | solo-claude | run_41cde29edd33 | 1 | solo (claude) ★ | 11,814 | [1936fde19249](../answers/study1/proofs/c_377302bcbbdd.lean) | PROVED | type_of% (literally the original's type) | 98k | yes | none |
| erdos-1090 | solo-codex | run_10018ea10b90 | 1 | solo (codex) ★ | 5,886 | [7532a7b35ea6](../answers/study1/proofs/c_84912fc47523.lean) | PROVED | type_of% (literally the original's type) | 33k | yes | none |
| erdos-1090 | solo-gemini | run_cc22d0a9a042 | 1 | solo (gemini) ★ | 13,777 | [2ac2a643e92f](../answers/study1/proofs/c_482aa3db2ae0.lean) | PROVED | type_of% (literally the original's type) | 164k | yes | none |
| erdos-1098 | best-of-mixed | run_2a5f85bbeb31 | 3† | maple (codex) ★ | 11,718 | [8b79b17ac6ec](../answers/study1/proofs/c_9c9f1e8cb313.lean) | PROVED | type_of% (literally the original's type) | 663k | yes | none |
| erdos-1098 | best-of-mixed | run_2a5f85bbeb31 | 4 | birch (codex) | 9,110 | [b67f16670754](../answers/study1/proofs/c_87409f7fa6e4.lean) | PROVED | type_of% (literally the original's type) | 860k | yes | none |
| erdos-1098 | best-of-mixed | run_2a5f85bbeb31 | 4 | maple (codex) | 12,349 | [ce41d6d251ee](../answers/study1/proofs/c_165a327c3cef.lean) | PROVED | type_of% (literally the original's type) | 860k | yes | none |
| erdos-1098 | independent | run_ffcb08627dd7 | 1† | prover-b (codex) ★ | 11,502 | [46238295814b](../answers/study1/proofs/c_8b8b369bbb6f.lean) | PROVED | type_of% (literally the original's type) | 255k | yes | none |
| erdos-1098 | independent | run_ffcb08627dd7 | 2 | prover-b (codex) | 14,126 | [e37f265a99e9](../answers/study1/proofs/c_6df046eaab0d.lean) | PROVED | type_of% (literally the original's type) | 428k | yes | none |
| erdos-1098 | leaderless-mixed | run_4e747a1854b0 | 1 | birch (codex) ★ | 5,508 | [8c3ec181ab41](../answers/study1/proofs/c_2b85f959b5fa.lean) | PROVED | type_of% (literally the original's type) | 243k | yes | none |
| erdos-1098 | leaderless-mixed | run_4e747a1854b0 | 1 | maple (codex) | 8,521 | [339311342cc7](../answers/study1/proofs/c_f82394e17ac4.lean) | PROVED | type_of% (literally the original's type) | 243k | yes | none |
| erdos-1098 | solo-claude | run_fc3c57afc295 | 4 | solo (claude) ★ | 13,577 | [cf597fce6e57](../answers/study1/proofs/c_362cc3c42821.lean) | PROVED | type_of% (literally the original's type) | 255k | yes | none |
| erdos-1098 | solo-codex | run_baea199d1256 | 1 | solo (codex) ★ | 8,125 | [c641725a9e24](../answers/study1/proofs/c_14a0bbc1bad8.lean) | PROVED | type_of% (literally the original's type) | 39k | yes | none |
| erdos-1098 | solo-gemini | run_def7878baf2c | 1 | solo (gemini) ★ | 27,172 | [537810b5be01](../answers/study1/proofs/c_42e8730a85f1.lean) | PROVED | type_of% (literally the original's type) | 229k | yes | none |
| erdos-1098 | swarm | run_746f96264e81 | 1 | prover-b (codex) ★ | 9,599 | [f615b06e27be](../answers/study1/proofs/c_c96d30f801c8.lean) | PROVED | type_of% (literally the original's type) | 224k | yes | none |
| erdos-966 (superseded) | swarm | run_93145318e061 | 4 | prover-b (codex) ★ | 7,726 | [bf2b2b99f7fe](../answers/study1/proofs/c_af08840bc7a2.lean) | PROVED | type_of% (literally the original's type) | 852k | yes | none |
| erdos-966 (superseded) | swarm | run_93145318e061 | 4 | literature (claude) | 7,912 | [820f664dd7f1](../answers/study1/proofs/c_038b87b9eae3.lean) | PROVED | type_of% (literally the original's type) | 852k | yes | none |
| erdos-966 (superseded) | swarm | run_93145318e061 | 4 | prover-a (claude) | 7,693 | [33ec9f579e59](../answers/study1/proofs/c_96c733823c31.lean) | PROVED | type_of% (literally the original's type) | 852k | yes | none |
| erdos-966 (superseded) | swarm | run_93145318e061 | 4 | skeptic (claude) | 7,728 | [20fce9511416](../answers/study1/proofs/c_a84b9141aee8.lean) | PROVED | type_of% (literally the original's type) | 852k | yes | none |
| erdos-966 (superseded) | swarm | run_93145318e061 | 5 | prover-b (codex) | 8,070 | [574dd4358a82](../answers/study1/proofs/c_e10bdc94d0df.lean) | PROVED | type_of% (literally the original's type) | 1113k | **no** | none |
| erdos-966 (superseded) | swarm | run_93145318e061 | 5 | prover-a (claude) | 7,945 | [0b9e7fb23a3e](../answers/study1/proofs/c_465a0dbf8fdf.lean) | PROVED | type_of% (literally the original's type) | 1113k | **no** | none |
| erdos-966 (superseded) | swarm | run_93145318e061 | 5 | skeptic (claude) | 7,726 | [f44fde7f6e81](../answers/study1/proofs/c_6ddcc9b0ba92.lean) | PROVED | type_of% (literally the original's type) | 1113k | **no** | none |

★ first passing proof in the run. † posted in a round the runner didn't stop on (the check finished after the runner read the board, typically because the posting turn timed out while waiting for the checker); it still counts at that round's tokens. Tokens at round end come from the recorded curve or the run log when the curve is missing; within budget = at most the run's cap. File = first 12 hex digits of the SHA-256 of the trimmed file, so identical reposts share it.

## Tokens to the first passing proof

Scoring uses the end of the round in which the first passing proof was posted. Sometimes the checker finished later and the runner kept working. These runs used more tokens in total than the score reflects.

| Problem | Setup | Run | Proof posted in round | Tokens at end of that round | Run total | Within budget either way |
|---|---|---|---|---|---|---|
| erdos-753 | independent | run_a4e290f06106 | 1 | 237,770 | 414,988 | yes |
| erdos-818 | solo-codex | run_3b9e6a155728 | 2 | 192,004 | 227,725 | yes |
| erdos-818 | solo-claude | run_6cfa30d75692 | 2 | 102,931 | 190,805 | yes |
| erdos-818 | independent | run_a5268abae436 | 1 | 147,686 | 378,861 | yes |
| erdos-948 | independent | run_a679481de43d | 1 | 264,631 | 548,597 | yes |
| erdos-1008 | solo-claude | run_6db4f5e0b64b | 2 | 145,971 | 186,412 | yes |
| erdos-1098 | independent | run_ffcb08627dd7 | 1 | 255,211 | 427,619 | yes |
| erdos-1008 | solo-gemini | run_6201facbc161 | 1 | 331,662 | 560,023 | yes |
| erdos-948 | leaderless-mixed | run_8a176c03d58d | 2 | 516,641 | 823,144 | yes |
| erdos-1090 | leaderless-mixed | run_23112b7141b4 | 1 | 204,147 | 397,320 | yes |
| erdos-966 | best-of-mixed | run_93c0d2ae8027 | 1 | 192,155 | 334,712 | yes |
| erdos-639 | best-of-mixed | run_71c99f1ab100 | 3 | 803,101 | 1,007,204 | no |
| erdos-818 | best-of-mixed | run_d4a68f1fb470 | 4 | 859,893 | 1,045,139 | no |
| erdos-948 | best-of-mixed | run_651e7ea80a2a | 3 | 713,903 | 937,886 | yes |
| erdos-1098 | best-of-mixed | run_2a5f85bbeb31 | 3 | 663,091 | 859,776 | yes |

## Red flags

None.

## Second-look items

None.

## Other notes

- `set_option` lines in passing files: set_option maxHeartbeats, set_option linter.style.moduleDocstring.
- Files that print their own axiom audit (`#print axioms`): 6.
- Imports used: FormalConjectures.ErdosProblems.«1008», FormalConjectures.ErdosProblems.«1090», FormalConjectures.ErdosProblems.«1098», FormalConjectures.ErdosProblems.«639», FormalConjectures.ErdosProblems.«753», FormalConjectures.ErdosProblems.«818», FormalConjectures.ErdosProblems.«948», FormalConjectures.ErdosProblems.«966», Mathlib, Mathlib.Combinatorics.HalesJewett, Mathlib.NumberTheory.Bertrand, Mathlib.Tactic.
- Statement forms: type_of% (literally the original's type) (110).
- Verdicts: PROVED 110.
- Files that reopen the problem's own namespace: 5 (any clash with an original name would fail to load; listed under red flags if found).
- Files mentioning sorry/admit/axiom/native_decide only inside comments or strings: 1.
- Original source files that carry a `formal_proof using lean4 at "<url>"` attribute (a published Lean proof exists): erdos-1008, erdos-1090, erdos-1098, erdos-639, erdos-753, erdos-818, erdos-948, erdos-966. Blind mode strips these attributes before prompting agents.
- Budget source: 53 proofs from curves, 57 proofs from logs, 0 from the run total, 0 unknown. Log totals vs run totals: all equal.
