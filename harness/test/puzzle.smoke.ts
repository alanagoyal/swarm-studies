// Exercise a complete submission and the visibility rules without using a model or Docker.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

process.loadEnvFile(".env.local");
const api = process.env.API_URL ?? "http://127.0.0.1:3001";
async function request(path: string, data?: object, method = data ? "POST" : "GET") {
  const r = await fetch(api + path, {
    method,
    headers: { authorization: `Bearer ${process.env.SWARM_KEY}`, "content-type": "application/json" },
    body: JSON.stringify(data),
  });
  const body = await r.json();
  assert.ok(r.ok, JSON.stringify(body));
  return body;
}

const { id } = await request("/api/runs", { question_id: "sb-schur-6", config: { smoke: true } });
const path = "/api/runs/" + id;
try {
  const submit = (candidate: string) => request(path + "/submissions", { agent: "a", round: 1, candidate });
  const invalid = await submit('{"parts":[[1,2]]}');
  assert.equal(invalid.valid, false);
  const answer = await submit(readFileSync("../problems/schur-6/found/codex63-545.json", "utf8"));
  assert.equal(answer.score, 545);
  const visible = async (params: string) => (await request(path + "/submissions?" + params)).best?.score;
  assert.equal(await visible("agent=b&round=1"), undefined);
  assert.equal(await visible("agent=b&round=2&alone=1"), undefined);
  assert.equal(await visible("agent=b&round=2"), 545);
  assert.equal(await visible("agent=a&round=1"), 545);
  assert.equal((await fetch(api + "/runs/" + id)).status, 200);
  console.log("Puzzle submission and board visibility checks passed.");
} finally {
  await request(path, { status: "stopped", stop_reason: "smoke test" }, "PATCH");
}
