// Builds the two sandbox images on Baseten: node scripts/build-images.ts [py|lean]
process.loadEnvFile(".env.local");
import { ImageBuilder, SandboxClient } from "@basetenlabs/sandbox";
const FC_REV = "fd5737c67684dc91279cdb2d54f7627e5e924b3c";
const client = new SandboxClient({ apiKey: process.env.BASETEN_API_KEY!, nodeUndici: !process.env.NODE_USE_ENV_PROXY });
const which = process.argv[2];
const builds = {
  py: () => client.images.push({ name: "oq-python", memory: 8192, builder: ImageBuilder.fromRegistry("python:3.12-slim-bookworm")
    .runCommands("pip install --no-cache-dir sympy==1.14.0 numpy networkx z3-solver python-sat ortools") , timeoutMs: 20 * 60_000 } as any),
  lean: () => client.images.push({ name: "oq-lean", memory: 32768, volume: 65536, builder: ImageBuilder.fromRegistry("debian:bookworm-slim")
    .aptInstall("ca-certificates", "curl", "git", "util-linux", "zstd")
    .env({ ELAN_HOME: "/opt/elan", PATH: "/opt/elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin" })
    .runCommands(
      "curl -sSfL https://raw.githubusercontent.com/leanprover/elan/v4.1.2/elan-init.sh | sh -s -- -y --no-modify-path --default-toolchain none",
      `git init -q /work/fc && cd /work/fc && git fetch -q --depth 1 https://github.com/google-deepmind/formal-conjectures ${FC_REV} && git checkout -q FETCH_HEAD`,
      "cd /work/fc && lake exe cache get && lake build FormalConjecturesUtil && chmod -R a+rX /opt/elan /work")
    .addLocalFile("sandbox/check.sh", "/work/check.sh").addLocalFile("sandbox/Verify.lean", "/work/Verify.lean"), timeoutMs: 90 * 60_000 } as any),
};
for (const k of Object.keys(builds) as (keyof typeof builds)[]) if (!which || which === k) {
  console.log("building", k, new Date().toISOString());
  try { const i = await builds[k](); console.log(k, i.status, new Date().toISOString()); }
  catch (e: any) { console.error(k, "FAILED", e.message, JSON.stringify(e.logs ?? "").slice(-3000)); process.exitCode = 1; }
}
