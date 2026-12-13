export type Question = {
  id: string; source: string; title: string; statement: string; source_url: string; refs: string[]; tags: string[];
  status: string; upstream_status: string | null; lean_module: string | null; lean_theorem: string | null;
  lean_source: string | null; lean_kind: string | null; license: string; upstream_rev: string;
  plain_title?: string | null; plain?: string | null; why?: string | null;
};
export const KINDS = ["plan", "claim", "lemma", "partial_result", "proof", "counterexample", "literature", "objection", "dead_end", "follow_up"] as const;
export type Kind = (typeof KINDS)[number];
export type Run = {
  id: string; question_id: string; status: "running" | "done" | "stopped" | "failed"; round: number; config: any;
  stop_reason: string | null; summary: string | null; follow_ups: string[]; report: Report | null; tokens: number; started_at: string; ended_at: string | null;
};
/** Written by the explainer agent. It carries no check status: the site derives that from the cited posts. */
export type Finding = { title: string; plain: string; kind: "proved" | "computed" | "cited" | "ruled_out"; posts: string[] };
export type Report = { headline: string; story: string; findings: Finding[]; still_open: string };
export type Contribution = {
  id: string; run_id: string; question_id: string; round: number; agent: string; role: string; kind: Kind; title: string; body: string;
  builds_on: string[]; objects_to: string | null; code_kind: "python" | "lean" | null; code: string | null; created_at: string; takeaway: string | null;
  check_status: "passed" | "lemma" | "failed" | "error" | "unavailable" | null; check_output: string | null; objections: number;
};
