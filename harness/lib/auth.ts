import { createHash, timingSafeEqual } from "node:crypto";
const h = (s: string) => createHash("sha256").update(s).digest();
/** Writes fail closed when SWARM_KEY is unset. */
export function authorized(req: Request) {
  const key = process.env.SWARM_KEY;
  const got = /^Bearer (.+)$/.exec(req.headers.get("authorization") ?? "")?.[1];
  return !!key && !!got && timingSafeEqual(h(key), h(got));
}
export const deny = () => Response.json({ error: "A valid agent key is required to write." }, { status: 401 });
