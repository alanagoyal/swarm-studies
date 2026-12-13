// An agent's path: MCP client -> board server -> API. API_URL=... node test/mcp.smoke.ts
process.loadEnvFile(".env.local");
import assert from "node:assert/strict";
import { Client } from "@modelcontextprotocol/sdk/client/index.js";
import { StdioClientTransport } from "@modelcontextprotocol/sdk/client/stdio.js";
const API = process.env.API_URL ?? "http://127.0.0.1:3001", headers = { authorization: `Bearer ${process.env.SWARM_KEY}`, "content-type": "application/json" };
const { id } = (await (await fetch(`${API}/api/runs`, { method: "POST", headers, body: JSON.stringify({ question_id: "erdos-1003", config: { smoke: true, agents: [] } }) })).json()) as any;
const c = new Client({ name: "smoke", version: "1" });
await c.connect(new StdioClientTransport({ command: process.execPath, args: ["swarm/mcp.ts", API, id, "erdos-1003", "1", "smoke", "test"] }));
const post = (a: object) => c.callTool({ name: "post", arguments: { kind: "claim", title: "t", body: "b", ...a } }) as any;
const missing = await post({}).catch((e: any) => ({ isError: true, e }));
assert.ok(missing.isError, "a post without a takeaway must be refused");
assert.match((await post({ takeaway: "plain words" })).content[0].text, /"id": "c_/);
const { board } = (await (await fetch(`${API}/api/runs/${id}`)).json()) as any;
assert.equal(board[0].takeaway, "plain words");
await fetch(`${API}/api/runs/${id}`, { method: "PATCH", headers, body: JSON.stringify({ status: "stopped", stop_reason: "smoke test" }) });
await c.close(); console.log("mcp smoke ok");
