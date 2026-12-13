import assert from "node:assert/strict";
import { test } from "node:test";
import { erdosStatus, parseLean } from "../lib/parse.ts";
test("formal-only proofs are not called open or solved", () => {
  assert.equal(erdosStatus("open (Lean)"), "claimed"); assert.equal(erdosStatus("open"), "open");
  assert.equal(erdosStatus("disproved (Lean)"), "solved"); assert.equal(erdosStatus("not provable"), "undecidable"); assert.equal(erdosStatus("new thing"), "unknown");
});
test("qualified names survive sections and attribute variants", () => {
  const p = parseLean("/-!\n# T\n[x](https://a.org/b)\n-/\nnamespace A\nsection s\n/-- one -/\n@[category research open, question, AMS 11]\ntheorem t1 : True := by sorry\nend s\n/-- two -/\n@[category research solved, AMS 5, formal_proof using lean4 at\n \"https://x\"]\nlemma B.t2 : True := by sorry\nend A\n");
  assert.deepEqual(p.theorems.map((t) => [t.name, t.category, t.kind, t.doc]), [["A.t1", "open", "question", "one"], ["A.B.t2", "solved", "claim", "two"]]);
  assert.deepEqual(p.urls, ["https://a.org/b"]);
});
