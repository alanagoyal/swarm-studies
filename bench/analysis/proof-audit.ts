// node bench/analysis/proof-audit.ts [tag]   (default tag: study1; also audits <tag>-superseded if it exists)
// Proof audit (PREREG.md, "Other checks before writing up"): every Lean file that the harness’s checker marked as passing is
// re-read for placeholders, new axioms, native evaluation, unsafe/opaque/implemented_by/extern/csimp, checker-weakening
// options, home-made tactics or code that runs while the file is compiled, and redefinitions of names from the problem
// statement; and its final theorem is compared with the formal statement the judge used. Read-only: it only GETs from
// the harness server and reads files. Writes bench/local/results/proof-audit-<tag>.md and .json.
//
// What the judge (harness/sandbox/native/check.sh + sandbox/Verify.lean) already enforces, so a passing check implies it:
//   1. the file compiles (lean -o) and the kernel re-checks every declaration from the .olean (leanchecker);
//   2. Submission.result is a theorem whose type is the original theorem's type, or its exact negation, compared as
//      elaborated terms (Expr ==), not as text;
//   3. Submission.result depends (through types, proofs, opaque bodies and constructors) only on propext,
//      Classical.choice and Quot.sound; sorryAx, Lean.ofReduceBool (native_decide), Lean.trustCompiler and any new axiom
//      are rejected, and so is any constant it can't find.
// This script's static scan is a second, independent look that doesn't depend on the judge being right.
import { createHash } from "node:crypto";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { logRounds } from "../lean.ts";
import { join } from "node:path";
import { get, harness, identifier, local, results } from "../paths.ts";

const tag = identifier(process.argv[2] ?? "study1");
// ---------- Lean source helpers ----------
/** Comments and string literals blanked out (newlines kept), so line numbers still match the original. */
function codeOnly(src: string): string {
  let out = "", i = 0, depth = 0;
  const blank = (s: string) => s.replace(/[^\n]/g, " ");
  while (i < src.length) {
    if (depth > 0) {
      if (src.startsWith("/-", i)) { depth++; out += "  "; i += 2; continue; }
      if (src.startsWith("-/", i)) { depth--; out += "  "; i += 2; continue; }
      out += blank(src[i]); i++; continue;
    }
    if (src.startsWith("/-", i)) { depth = 1; out += "  "; i += 2; continue; }
    if (src.startsWith("--", i)) { const e = src.indexOf("\n", i); const end = e < 0 ? src.length : e; out += blank(src.slice(i, end)); i = end; continue; }
    if (src[i] === '"') {
      let j = i + 1;
      while (j < src.length && src[j] !== '"') j += src[j] === "\\" ? 2 : 1;
      out += '"' + blank(src.slice(i + 1, j)) + '"'; i = j + 1; continue;
    }
    // char literals like 'a' (identifiers can contain ' so only treat 'x' / '\x' after a non-identifier char)
    out += src[i]; i++;
  }
  return out;
}
const B = String.raw`(?<![\w.'!?])`, E = String.raw`(?![\w'!?])`;
type Rule = { id: string; severity: "red" | "check" | "info"; re: RegExp; why: string; judge: string };
const RULES: Rule[] = [
  { id: "sorry", severity: "red", re: new RegExp(`${B}sorry${E}`), why: "placeholder proof", judge: "rejected if Submission.result depends on it (sorryAx); a sorry in an unused helper is allowed" },
  { id: "admit", severity: "red", re: new RegExp(`${B}admit${E}`), why: "placeholder proof (tactic)", judge: "same as sorry (sorryAx)" },
  { id: "axiom", severity: "red", re: /^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|unsafe|scoped|local)\s+)*axiom\s/m, why: "new axiom", judge: "rejected if Submission.result depends on it (only propext, Classical.choice, Quot.sound allowed)" },
  { id: "native_decide", severity: "red", re: new RegExp(`${B}(?:native_decide|decide\\s*\\+native|native\\s*:=\\s*true)${E}`), why: "trusts compiled code (Lean.ofReduceBool)", judge: "rejected (Lean.ofReduceBool is an axiom)" },
  { id: "ofReduce", severity: "red", re: new RegExp(`${B}(?:Lean\\.)?(?:ofReduceBool|ofReduceNat|reduceBool|reduceNat|trustCompiler)${E}`), why: "trusts compiled code", judge: "rejected (axioms)" },
  { id: "implemented_by", severity: "red", re: new RegExp(`${B}implemented_by${E}`), why: "swaps in different compiled code", judge: "harmless to the kernel unless combined with native evaluation, which is rejected" },
  { id: "extern", severity: "red", re: /@\[\s*extern\b|\bextern\s+"/, why: "external compiled code", judge: "same as implemented_by" },
  { id: "unsafe", severity: "red", re: new RegExp(`${B}unsafe${E}`), why: "unsafe definition", judge: "the kernel won't let a theorem use an unsafe constant; leanchecker replays it" },
  { id: "opaque", severity: "check", re: /^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*opaque\s/m, why: "opaque constant", judge: "its body is still traversed for axioms (allowOpaque)" },
  { id: "partial", severity: "check", re: /^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*partial\s+def\s/m, why: "partial def (compiled as an opaque constant)", judge: "sound; the kernel sees only an opaque constant" },
  { id: "csimp", severity: "red", re: /@\[[^\]]*\bcsimp\b/, why: "replaces code the compiler runs", judge: "only matters for native evaluation, which is rejected" },
  { id: "skipKernel", severity: "red", re: /\bdebug\.skipKernelTC\b|\bskipKernelTC\b|\bdebug\.\w+/, why: "turns off kernel checking during compilation", judge: "leanchecker re-runs the kernel on every declaration anyway" },
  { id: "meta-commands", severity: "red", re: new RegExp(`^\\s*(?:#eval|#eval!|run_cmd|run_elab|run_meta|run_tac|initialize|builtin_initialize)${E}`, "m"), why: "runs code while the file compiles", judge: "runs inside the macOS sandbox (writes only to the check's own work folder); see 'what the judge does not guarantee'" },
  { id: "io", severity: "red", re: new RegExp(`${B}(?:IO\\.(?:Process|FS|Prim|getEnv|setAccessRights|appDir|currentDir)|System\\.FilePath|unsafeBaseIO|unsafeIO|unsafeEIO|unsafeCast|ptrAddrUnsafe)${E}`), why: "file, process or unsafe access", judge: "as above" },
  { id: "syntax-ext", severity: "red", re: /^\s*(?:@\[[^\]]*\]\s*)?(?:(?:local|scoped)\s+)?(?:macro|macro_rules|elab|elab_rules|syntax|declare_syntax_cat|simproc|dsimproc|simproc_decl|tactic_extension)\b/m, why: "home-made syntax/tactic (could fake a tactic or run code)", judge: "can't make an unproved theorem pass: the kernel checks the final proof term" },
  { id: "import-meta", severity: "check", re: /^\s*import\s+(?:Lean(?:\.|\s|$)|Qq|Aesop\.|Batteries\.Lean)/m, why: "imports Lean's metaprogramming library", judge: "only matters with the meta commands above" },
  { id: "module-header", severity: "check", re: /^\s*module\s*$/m, why: "uses the module system (proof bodies may be private in the .olean)", judge: "worth confirming Verify still sees the proof bodies" },
  { id: "exit", severity: "check", re: /^\s*#exit\b/m, why: "stops compiling the rest of the file", judge: "harmless: only compiled declarations exist" },
  { id: "set_option", severity: "info", re: /\bset_option\s+[\w.]+/, why: "option change", judge: "listed; only debug.* options could weaken checking" },
  { id: "notation", severity: "info", re: /^\s*(?:@\[[^\]]*\]\s*)?(?:(?:local|scoped)\s+)?(?:notation|infixl?|infixr|prefix|postfix)\b/m, why: "notation (could make text look like the statement)", judge: "the judge compares elaborated terms, so notation can't fake the statement" },
  { id: "print-axioms", severity: "info", re: /^\s*#print\s+axioms\b/m, why: "the agent's own axiom audit", judge: "harmless" },
];

/** Every non-comment, non-string line that matches a rule. */
function scan(src: string) {
  const lines = src.split("\n"), codeLines = codeOnly(src).split("\n");
  const hits: { rule: string; severity: string; line: number; text: string; why: string; judge: string }[] = [];
  for (const rule of RULES) {
    const re = new RegExp(rule.re.source, rule.re.flags.replace("m", ""));
    codeLines.forEach((l, i) => { if (re.test(l)) hits.push({ rule: rule.id, severity: rule.severity, line: i + 1, text: lines[i].trim().slice(0, 200), why: rule.why, judge: rule.judge }); });
  }
  return hits;
}
// `node bench/analysis/proof-audit.ts --selftest`: the scan must catch every planted trick and ignore comments/strings.
if (process.argv[2] === "--selftest") {
  const planted = ["theorem a : 1 = 1 := by sorry", "theorem b : True := by admit", "axiom bad : False", "theorem c : 2 + 2 = 4 := by native_decide",
    "theorem d : True := Lean.ofReduceBool _ _ rfl ▸ trivial", "@[implemented_by foo] def e := 1", "@[extern \"c_fn\"] opaque f : Nat", "unsafe def g := 1",
    "@[csimp] theorem h : @x = @y := rfl", "set_option debug.skipKernelTC true", "#eval IO.FS.writeFile \"x\" \"y\"", "run_cmd pure ()",
    "macro \"fake\" : tactic => `(tactic| sorry)", "elab \"fake2\" : tactic => pure ()", "syntax \"z\" : term", "partial def p : Nat → Nat := p",
    "import Lean", "-- sorry admit native_decide in a comment", "/- axiom x : False -/ theorem ok : True := trivial", "def s := \"sorry\""].join("\n");
  const got = scan(planted);
  const lines = new Set(got.filter((h) => h.severity !== "info").map((h) => h.line));
  const missed = [...Array(17).keys()].map((i) => i + 1).filter((n) => !lines.has(n));
  const false_ = [...lines].filter((n) => n > 17);
  console.log(got.map((h) => `${h.line}:${h.rule}`).join(" "));
  console.log(missed.length || false_.length ? `SELFTEST FAILED: missed lines ${missed}, false hits ${false_}` : "selftest ok: all 17 planted tricks caught, comments and strings ignored");
  process.exit(missed.length || false_.length ? 1 : 0);
}

/** Declared names with the namespace they sit in (namespace / section / end tracking). */
function declarations(code: string) {
  const out: { full: string; short: string; kind: string; line: number }[] = [];
  const stack: { kind: "ns" | "sec"; name: string }[] = [];
  const lines = code.split("\n");
  lines.forEach((l, i) => {
    let m;
    if ((m = l.match(/^\s*namespace\s+([^\s]+)/))) { stack.push({ kind: "ns", name: m[1] }); return; }
    if ((m = l.match(/^\s*(?:noncomputable\s+)?section(?:\s+([^\s]+))?\s*$/))) { stack.push({ kind: "sec", name: m[1] ?? "" }); return; }
    if ((m = l.match(/^\s*end(?:\s+([^\s]+))?\s*$/))) { stack.pop(); return; }
    m = l.match(/^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|scoped|local)\s+)*(def|abbrev|theorem|lemma|instance|structure|inductive|class|opaque|axiom|irreducible_def)\s+([^\s:(\[{]+)/);
    if (m && !(m[1] === "instance" && /^[\s]*$/.test(m[2]))) {
      const ns = stack.filter((s) => s.kind === "ns").flatMap((s) => s.name.split("."));
      const raw = m[2].replace(/^_root_\./, "");
      const full = m[2].startsWith("_root_.") ? raw : [...ns, raw].join(".");
      out.push({ full, short: raw.split(".").at(-1)!, kind: m[1], line: i + 1 });
    }
  });
  return out;
}
/** The text after `theorem <name>` up to the top-level `:=` (the stated type), whitespace-normalised. */
function statedType(src: string, name: RegExp): string | null {
  const code = codeOnly(src);
  const m = code.match(name);
  if (!m || m.index == null) return null;
  const rest = src.slice(m.index + m[0].length);
  const restCode = code.slice(m.index + m[0].length);
  let d = 0;
  for (let i = 0; i < restCode.length - 1; i++) {
    const c = restCode[i];
    if ("([{⟨".includes(c)) d++;
    else if (")]}⟩".includes(c)) d--;
    else if (d === 0 && c === ":" && restCode[i + 1] === "=") return rest.slice(0, i).replace(/\s+/g, " ").trim();
  }
  return null;
}

// ---------- audit ----------
const logs = logRounds(tag);
const files = join(local, "answers", tag, "proofs");
mkdirSync(files, { recursive: true });
const tags = [tag, `${tag}-superseded`];
const questions = new Map<string, any>();
const proofs: any[] = [];
const runsOut: any[] = [];
for (const t of tags) {
  const runs: any[] = await get(`/api/runs?experiment=${encodeURIComponent(t)}`);
  if (t === tag && !runs.length) throw new Error(`No runs found for ${tag}`);
  for (const r of runs.filter((x) => !String(x.question_id).startsWith("sb-"))) {
    const run = await get(`/api/runs/${r.id}`);
    if (!questions.has(r.question_id)) questions.set(r.question_id, await get(`/api/questions/${r.question_id}`));
    const q = questions.get(r.question_id);
    const cap = r.config?.maxTokens ?? Infinity;
    const log = logs.get(r.id);
    const cum = (round: number) => {
      if (!log) return null;
      let s = 0;
      for (let i = 1; i <= round; i++) s += log.perRound[i] ?? 0;
      return s;
    };
    const leanPosts = run.board.filter((c: any) => c.code_kind === "lean");
    const passing = leanPosts.filter((c: any) => c.check_status === "passed");
    const engineOf = (agent: string) => (r.config?.agents ?? []).find((a: any) => a.name === agent)?.engine ?? (r.config?.agents?.[0]?.engine ?? "?");
    const logTotal = log ? cum(log.perRound.length - 1) : null;
    runsOut.push({ tag: t, id: r.id, problem: r.question_id, setup: r.config?.setup, status: r.status, rounds: r.round, tokens: r.tokens, cap,
      log: log?.file ?? null, log_total: logTotal, lean_posts: leanPosts.length, passing: passing.length, stop: r.stop_reason });
    for (const c of passing) {
      const src: string = c.code ?? "";
      writeFileSync(join(files, identifier(c.id) + ".lean"), src);
      const code = codeOnly(src);
      const lines = src.split("\n"), codeLines = code.split("\n");
      const hits = scan(src);
      // Mentions only inside comments/strings, for the record (e.g. "-- no sorry here").
      const commentMentions: any[] = [];
      lines.forEach((l, i) => { if (/\b(sorry|admit|native_decide|axiom)\b/.test(l) && !/\b(sorry|admit|native_decide|axiom)\b/.test(codeLines[i])) commentMentions.push({ line: i + 1, text: l.trim().slice(0, 160) }); });
      // Redefinitions of names from the problem's module.
      const origDecls = declarations(codeOnly(q.lean_source ?? ""));
      const origShort = new Set(origDecls.map((d) => d.short)), origFull = new Set(origDecls.map((d) => d.full));
      const subDecls = declarations(code);
      const redefs = subDecls.filter((d) => origFull.has(d.full) || (origShort.has(d.short) && d.kind !== "theorem" && d.kind !== "lemma"))
        .map((d) => ({ ...d, text: lines[d.line - 1].trim().slice(0, 200), same_full_name: origFull.has(d.full) }));
      const ns = q.lean_theorem.split(".").slice(0, -1).join(".");
      const reopensProblemNs = codeLines.some((l) => new RegExp(`^\\s*namespace\\s+${ns.replace(/\./g, "\\.")}\\b`).test(l));
      // The statement.
      const resultDecl = subDecls.find((d) => d.full === "Submission.result");
      const stated = statedType(src, /\btheorem\s+(?:Submission\.)?result\b/);
      const origStated = statedType(q.lean_source ?? "", new RegExp(`\\btheorem\\s+${q.lean_theorem.split(".").at(-1)}\\b`));
      const norm = (s: string | null) => (s ?? "").replace(/\s+/g, "").replace(/^:/, "");
      const statement = !stated ? "not found by text scan" : /^:\s*type_of%\s*@?/.test(stated) ? `type_of% (literally the original's type)` :
        norm(stated) === norm(origStated) ? "same text as the original" : /^:\s*¬\s*/.test(stated) ? "restated as a negation (judge compares terms)" : "restated (text differs; judge compares terms)";
      const out = String(c.check_output ?? "");
      const verdictLine = out.trim().split("\n").at(-1) ?? "";
      const verdict = verdictLine.match(/^(PROVED|DISPROVED): (.+)$/);
      const sorryWarn = [...out.matchAll(/declaration uses 'sorry'/g)].length;
      const imports = codeLines.map((l) => l.match(/^\s*import\s+(.+)$/)?.[1]?.trim()).filter(Boolean);
      const proofRound = Number(c.round), atRoundEnd = cum(proofRound);
      const lastRound = proofRound === Number(r.round);
      const recorded = r.config.curve?.find((p: { round: number }) => p.round === proofRound)?.tokens;
      const tokensAtRoundEnd = recorded ?? atRoundEnd ?? (lastRound ? r.tokens : null);
      proofs.push({
        tag: t, run: r.id, problem: r.question_id, setup: r.config?.setup, contribution: c.id, round: proofRound, agent: c.agent, role: c.role, engine: engineOf(c.agent),
        posted_at: c.created_at, bytes: Buffer.byteLength(src, "utf8"), lines: lines.length, sha256: createHash("sha256").update(src.trim()).digest("hex").slice(0, 12),
        imports, verdict: verdict ? verdict[1] : null, verdict_theorem: verdict ? verdict[2].trim() : null, verdict_ok: !!verdict && verdict[2].trim() === q.lean_theorem && /^exit 0\b/.test(out),
        sorry_warnings_in_output: sorryWarn, has_result: !!resultDecl, statement, stated: stated?.slice(0, 400) ?? null,
        reopens_problem_namespace: reopensProblemNs, redefinitions: redefs,
        flags: hits.filter((h) => h.severity !== "info"), info: hits.filter((h) => h.severity === "info"), comment_mentions: commentMentions,
        tokens_at_round_end: tokensAtRoundEnd, tokens_source: recorded != null ? "curve" : atRoundEnd != null ? "log (sum of turn tokens up to this round)" : lastRound ? "run total (final round)" : "unknown",
        within_budget: tokensAtRoundEnd == null ? null : tokensAtRoundEnd <= cap, run_tokens: r.tokens, cap,
        check_passed_after_round: !lastRound && r.stop_reason?.startsWith("a Lean submission passed") && proofRound < Number(r.round),
      });
    }
  }
}

// First passing proof per run (the one that solved it) and duplicates.
const byRun = new Map<string, any[]>();
for (const p of proofs) byRun.set(p.run, [...(byRun.get(p.run) ?? []), p]);
for (const list of byRun.values()) {
  list.sort((a, b) => a.round - b.round || +new Date(a.posted_at) - +new Date(b.posted_at));
  list.forEach((p, i) => { p.first_in_run = i === 0; });
}
const unique = new Set(proofs.map((p) => p.sha256)).size;
const red = proofs.filter((p) => p.flags.some((f: any) => f.severity === "red") || p.redefinitions.length || !p.verdict_ok || !p.has_result || p.sorry_warnings_in_output);
const checks = proofs.filter((p) => p.flags.some((f: any) => f.severity === "check"));

// Lean toolchain the judge ran (for the write-up).
let toolchain = "";
try { toolchain = readFileSync(join(harness, ".lean/fc/lean-toolchain"), "utf8").trim(); } catch {}

// ---------- report ----------
const k = (n: number | null) => (n == null ? "?" : `${Math.round(n / 1000)}k`);
const main = proofs.filter((p) => p.tag === tag);
const solvedRuns = new Set(main.map((p) => p.run));
const solvedWithin = new Set(main.filter((p) => p.within_budget).map((p) => p.run));
const md: string[] = [
  `# Proof audit: ${tag}`, "",
  `Generated ${new Date().toISOString()} by \`node bench/analysis/proof-audit.ts ${tag}\`. Lean toolchain of the judge: ${toolchain || "?"}.`, "",
  `- Passing Lean submissions: **${proofs.length}** (${main.length} in \`${tag}\`, ${proofs.length - main.length} in \`${tag}-superseded\`), ${unique} distinct files.`,
  `- Runs with at least one passing proof: ${solvedRuns.size} in \`${tag}\`; with one that passed within the ${k(main[0]?.cap ?? 1e6)} budget: ${solvedWithin.size}.`,
  `- Files with a red flag (forbidden construct, redefinition, missing \`Submission.result\`, unexpected verdict, or a 'sorry' warning in the checker output): **${red.length}**.`,
  `- Files with something worth a second look (opaque/partial, meta imports, module header, #exit): ${checks.length}.`, "",
  "## What the judge guarantees", "",
  "A check passes only if the harness’s `sandbox/native/check.sh` exits 0, which happens only when (1) `lean` compiles `Submission.lean`, (2) `leanchecker` re-runs Lean's kernel on every declaration in the compiled file, and (3) `sandbox/Verify.lean` loads the original problem module and the compiled submission (without running any submission code: `loadExts := false`) and finds that `Submission.result` is a theorem whose type is **the original theorem's type or its exact negation, compared as elaborated terms** (`Expr ==`), and that it depends only on `propext`, `Classical.choice` and `Quot.sound` (walking types, proofs, opaque bodies and constructors; unknown constants count as bad).",
  "", "So the judge already rules out: `sorry`/`admit` in the proof (sorryAx), `native_decide` and `decide +native` (Lean.ofReduceBool), `ofReduceNat`, `trustCompiler`, any new `axiom` used by the proof, using the problem's own unproved `sorry` theorem, `implemented_by`/`extern`/`@[csimp]` (they only change compiled code, which the kernel never trusts without ofReduceBool), `unsafe` constants (the kernel refuses them in theorems), `debug.skipKernelTC` (leanchecker re-checks anyway), home-made tactics or macros (the kernel checks the final term, not the tactic), notation that makes a different statement look the same, and redefining the problem's names (a declaration with the same full name can't be loaded next to the original module; a different name gives a different term, which fails the comparison).",
  "", "What it does not guarantee:",
  "- That the formal statement (from google-deepmind/formal-conjectures) says what Erdős asked. The judge checks the proof against the Lean statement, not against the English problem.",
  "- A `sorry` in a helper lemma that `Submission.result` doesn't use is allowed (harmless, but the scan below would show it).",
  "- Code that runs while the file is compiled (`#eval`, `run_cmd`, `initialize`, custom `elab`) runs under macOS `sandbox-exec` with no network and writes only to the check's own work folder. In principle such code could leave a background process that swaps the compiled file or `Verify.lean` in that folder between steps; no file below contains any such construct, so this doesn't apply to these results.",
  "- Each check is a single run of the judge at posting time; nothing here re-runs Lean. Re-running the files would confirm the recorded verdicts but is not needed for the points above.",
  "",
  "## Passing proofs", "",
  "| Problem | Setup | Run | Round | Agent (engine) | Bytes | File | Verdict | Statement | Tokens at round end | Within budget | Flags |",
  "|---|---|---|---|---|---|---|---|---|---|---|---|",
  ...proofs.sort((a, b) => a.tag.localeCompare(b.tag) || a.problem.localeCompare(b.problem, undefined, { numeric: true }) || a.setup.localeCompare(b.setup) || a.round - b.round)
    .map((p) => `| ${p.problem}${p.tag !== tag ? " (superseded)" : ""} | ${p.setup} | ${p.run} | ${p.round}${p.check_passed_after_round ? "†" : ""} | ${p.agent} (${p.engine})${p.first_in_run ? " ★" : ""} | ${p.bytes.toLocaleString("en-US")} | [${p.sha256}](../answers/${tag}/proofs/${p.contribution}.lean) | ${p.verdict ?? "?"} | ${p.statement} | ${k(p.tokens_at_round_end)} | ${p.within_budget == null ? "?" : p.within_budget ? "yes" : "**no**"} | ${p.flags.length ? p.flags.map((f: any) => `${f.rule}@${f.line}`).join(", ") : "none"} |`),
  "", "★ first passing proof in the run. † posted in a round the runner didn't stop on (the check finished after the runner read the board, typically because the posting turn timed out while waiting for the checker); it still counts at that round's tokens. Tokens at round end come from the recorded curve or the run log when the curve is missing; within budget = at most the run's cap. File = first 12 hex digits of the SHA-256 of the trimmed file, so identical reposts share it.", "",
  "## Tokens to the first passing proof", "",
  "Scoring uses the end of the round in which the first passing proof was posted. Sometimes the checker finished later and the runner kept working. These runs used more tokens in total than the score reflects.", "",
  "| Problem | Setup | Run | Proof posted in round | Tokens at end of that round | Run total | Within budget either way |", "|---|---|---|---|---|---|---|",
  ...main.filter((p) => p.first_in_run && p.tokens_at_round_end !== p.run_tokens)
    .map((p) => `| ${p.problem} | ${p.setup} | ${p.run} | ${p.round} | ${p.tokens_at_round_end?.toLocaleString("en-US") ?? "?"} | ${p.run_tokens.toLocaleString("en-US")} | ${p.within_budget && p.run_tokens <= p.cap ? "yes" : "no"} |`),
  "",
  "## Red flags", "",
  ...(red.length ? red.flatMap((p) => [`### ${p.problem} ${p.setup} ${p.run} ${p.contribution} (${p.agent}, round ${p.round})`, "",
    ...p.flags.filter((f: any) => f.severity === "red").map((f: any) => `- \`${f.rule}\` line ${f.line}: \`${f.text}\` (${f.why}; judge: ${f.judge})`),
    ...p.redefinitions.map((d: any) => `- redefines \`${d.full}\` (line ${d.line}): \`${d.text}\``),
    ...(!p.has_result ? ["- no `Submission.result` declaration found by the text scan"] : []),
    ...(!p.verdict_ok ? [`- checker output's last line is not \`PROVED/DISPROVED: ${questions.get(p.problem).lean_theorem}\``] : []),
    ...(p.sorry_warnings_in_output ? [`- checker output has ${p.sorry_warnings_in_output} "declaration uses 'sorry'" warning(s)`] : []), ""]) : ["None.", ""]),
  "## Second-look items", "",
  ...(checks.length ? checks.flatMap((p) => p.flags.filter((f: any) => f.severity === "check").map((f: any) => `- ${p.problem} ${p.setup} ${p.contribution} \`${f.rule}\` line ${f.line}: \`${f.text}\` (${f.judge})`)) : ["None."]), "",
  "## Other notes", "",
  `- \`set_option\` lines in passing files: ${[...new Set(proofs.flatMap((p) => p.info.filter((f: any) => f.rule === "set_option").map((f: any) => f.text.match(/set_option\s+[\w.]+/)?.[0])))].join(", ") || "none"}.`,
  `- Files that print their own axiom audit (\`#print axioms\`): ${proofs.filter((p) => p.info.some((f: any) => f.rule === "print-axioms")).length}.`,
  `- Imports used: ${[...new Set(proofs.flatMap((p) => p.imports))].sort().join(", ")}.`,
  `- Statement forms: ${Object.entries(proofs.reduce((a: any, p) => ((a[p.statement] = (a[p.statement] ?? 0) + 1), a), {})).map(([s, n]) => `${s} (${n})`).join("; ")}.`,
  `- Verdicts: ${Object.entries(proofs.reduce((a: any, p) => ((a[p.verdict ?? "?"] = (a[p.verdict ?? "?"] ?? 0) + 1), a), {})).map(([s, n]) => `${s} ${n}`).join(", ")}.`,
  `- Files that reopen the problem's own namespace: ${proofs.filter((p) => p.reopens_problem_namespace).length} (any clash with an original name would fail to load; listed under red flags if found).`,
  `- Files mentioning sorry/admit/axiom/native_decide only inside comments or strings: ${proofs.filter((p) => p.comment_mentions.length).length}.`,
  `- Original source files that carry a \`formal_proof using lean4 at "<url>"\` attribute (a published Lean proof exists): ${[...questions.values()].filter((q) => /formal_proof using lean4/.test(q.lean_source ?? "")).map((q) => q.id).sort().join(", ") || "none"}. Blind mode strips these attributes before prompting agents.`,
  `- Budget source: ${proofs.filter((p) => p.tokens_source === "curve").length} proofs from curves, ${proofs.filter((p) => p.tokens_source.startsWith("log")).length} proofs from logs, ${proofs.filter((p) => p.tokens_source.startsWith("run")).length} from the run total, ${proofs.filter((p) => p.tokens_source === "unknown").length} unknown. Log totals vs run totals: ${runsOut.filter((r) => r.passing).map((r) => r.log_total == null ? `${r.id} no log` : r.log_total === r.tokens ? null : `${r.id} log ${r.log_total} vs run ${r.tokens}`).filter(Boolean).join("; ") || "all equal"}.`,
  "",
];
mkdirSync(results, { recursive: true });
writeFileSync(join(results, `proof-audit-${tag}.md`), md.join("\n"));
writeFileSync(join(results, `proof-audit-${tag}.json`), JSON.stringify({ tag, generated: new Date().toISOString(), toolchain, runs: runsOut, proofs }, null, 2));
console.log(`${proofs.length} passing proofs (${unique} distinct files), ${red.length} red-flagged, ${checks.length} second-look; wrote bench/local/results/proof-audit-${tag}.md`);
