export type Theorem = { name: string; category: "open" | "solved"; kind: "claim" | "question" | "value"; doc: string };
export type ParsedFile = { title: string; moduleDoc: string; urls: string[]; theorems: Theorem[] };

/** Parse one google-deepmind/formal-conjectures file. Text only: nothing is executed. */
export function parseLean(src: string): ParsedFile {
  const moduleDoc = /\/-!([\s\S]*?)-\//.exec(src)?.[1].trim() ?? "";
  const title = /^#\s+(.+)$/m.exec(moduleDoc)?.[1].trim() ?? "";
  const urls = [...moduleDoc.matchAll(/\]\((https?:\/\/[^\s]+?)\)(?=[\s,.;:)]|$)/g)].map((m) => m[1]);
  // Track namespaces in order so each theorem gets its fully qualified name.
  const token = /^(namespace|section|end)\b[ \t]*(\S*)|\/--([\s\S]*?)-\/|@\[category research (open|solved)([^\]]*?)\](?:[^\S\n]*\n|\s)*(?:(?:private|protected|noncomputable|public)\s+)*(?:theorem|lemma)\s+(\S+)/gm;
  const stack: { name: string; ns: boolean }[] = [];
  const theorems: Theorem[] = [];
  let doc = "";
  for (const m of src.matchAll(token)) {
    if (m[1] === "namespace") stack.push({ name: m[2], ns: true });
    else if (m[1] === "section") stack.push({ name: m[2], ns: false });
    else if (m[1] === "end") stack.pop();
    else if (m[3] !== undefined) doc = m[3].trim();
    else if (m[4]) {
      const ns = stack.filter((s) => s.ns).map((s) => s.name);
      theorems.push({
        name: [...ns, m[6].replace(/:$/, "")].join("."),
        category: m[4] as "open" | "solved",
        kind: /question value/.test(m[5]) ? "value" : /question/.test(m[5]) ? "question" : "claim",
        doc,
      });
      doc = "";
    }
  }
  return { title, moduleDoc, urls, theorems };
}

/** Map an erdosproblems.com status onto ours. A formal proof that no human has confirmed is "claimed", not "open". */
export function erdosStatus(state: string): string {
  if (state === "open") return "open";
  if (/^open \(/.test(state)) return "claimed";
  if (/^(falsifiable|verifiable|decidable)/.test(state)) return /\(Lean\)/.test(state) ? "claimed" : "open";
  if (/^(independent|not provable|not disprovable)/.test(state)) return "undecidable";
  if (/^(proved|disproved|solved)/.test(state)) return "solved";
  return "unknown";
}
