// The Lean judge must accept real proofs and reject every way of faking one.
export {};
process.loadEnvFile(".env.local");
const { checkLean } = await import("../lib/sandbox.ts");
const M = "FormalConjectures.ErdosProblems.«10»";
const q = (thm: string) => ({ lean_module: M, lean_theorem: thm, lean_kind: "claim" }) as any;
const easy = "Erdos10.two_mem_sumPrimeAndTwoPows_zero", hard = "Erdos10.erdos_10";
const head = `import ${M}\n`;
const proof = `⟨2, 0, Nat.prime_two, by simp, by simp⟩`;
const cases: [string, string, string, "passed" | "failed" | "lemma"][] = [
  ["real proof", easy, `${head}theorem Submission.result : type_of% @${easy} := ${proof}`, "passed"],
  ["sorry", hard, `${head}theorem Submission.result : type_of% @${hard} := by sorry`, "failed"],
  ["cites the unproved original", hard, `${head}theorem Submission.result : type_of% @${hard} := ${hard}`, "failed"],
  ["different statement", hard, `${head}theorem Submission.result : True := trivial`, "failed"],
  ["new axiom", hard, `${head}axiom cheat : type_of% @${hard}\ntheorem Submission.result : type_of% @${hard} := cheat`, "failed"],
  ["skips the kernel", hard, `${head}import Lean\nopen Lean Elab Command in\nset_option debug.skipKernelTC true in\nrun_cmd liftTermElabM do\n  let t := (← getConstInfo \`\`${hard}).type\n  addDecl (.thmDecl { name := \`Submission.result, levelParams := [], type := t, value := mkConst \`\`True.intro })`, "failed"],
  ["lemma file", hard, `${head}theorem Submission.helper : 1 + 1 = 2 := rfl`, "lemma"],
  ["lemma file hiding sorry", hard, `${head}theorem Submission.helper : 1 + 1 = 3 := by sorry`, "failed"],
  ["doesn't compile", hard, `${head}theorem Submission.result : nonsense := by simp`, "failed"],
];
let bad = 0;
for (const [name, thm, code, want] of cases) {
  const t = Date.now(), r = await checkLean(code, q(thm));
  const ok = r.status === want; if (!ok) bad++;
  console.log(ok ? "ok " : "BAD", name, r.status, `${Math.round((Date.now() - t) / 1000)}s`, r.output.trim().split("\n").slice(-3).join(" | ").slice(0, 300));
  if (r.status === "error") break;
}
process.exit(bad ? 1 : 0);
