import { notFound } from "next/navigation";
import { board, getRun } from "../../../lib/data.ts";
import { task } from "../../../lib/bench.ts";
import { best, subs } from "../../../lib/submissions.ts";
import { Live } from "../../live.tsx";

export const dynamic = "force-dynamic";

export default async function Page({ params }: { params: Promise<{ id: string }> }) {
  const run = await getRun((await params).id);
  if (!run) notFound();
  const posts = await board(run.id);
  const puzzle = task(run.question_id);
  const submissions = puzzle ? await subs(run.id) : [];
  const top = puzzle && best(puzzle, submissions);
  return <>
    <h1>{run.question_id} · {String(run.config.setup ?? run.id)}</h1>
    <p>{run.status === "running" ? <Live /> : run.status} · round {run.round} · {run.tokens.toLocaleString("en-US")} tokens</p>
    {run.stop_reason && <p>{run.stop_reason}</p>}
    {puzzle && <p>{submissions.length} submissions · Best across all rounds, including any over budget: {top?.score ?? "none"}</p>}
    <details><summary>Run settings</summary><pre>{JSON.stringify(run.config, null, 2)}</pre></details>
    {posts.map(post => <article key={post.id} id={post.id}>
      <small>Round {post.round} · {post.agent} · {post.kind} {post.check_status && `· ${post.check_status}`}</small>
      <h2>{post.title}</h2>
      <p>{post.takeaway}</p>
      <details><summary>Full post</summary><pre>{post.body}</pre></details>
      {post.code && <details><summary>{post.code_kind} and checker output</summary><pre>{post.code}</pre><pre>{post.check_output}</pre></details>}
    </article>)}
  </>;
}
