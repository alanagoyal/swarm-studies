import Link from "next/link";
import { recentRuns } from "../lib/data.ts";
import { Live } from "./live.tsx";

export const dynamic = "force-dynamic";

export default async function Home() {
  const runs = await recentRuns();
  return <>
    <h1>Recent runs</h1>
    {runs.length === 0 && <p>The server is ready. Start a study from the repository root.</p>}
    {runs.some(r => r.status === "running") && <Live />}
    {runs.map(r => <article key={r.id}>
      <Link href={`/runs/${r.id}`}>{r.question_id} · {String(r.config.setup ?? r.id)}</Link>
      <small>{String(r.config.experiment ?? "Manual run")} · {r.status} · round {r.round} · {r.tokens.toLocaleString("en-US")} tokens</small>
    </article>)}
  </>;
}
