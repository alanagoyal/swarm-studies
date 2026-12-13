import type { NextConfig } from "next";
const config: NextConfig = { serverExternalPackages: ["@electric-sql/pglite", "pg", "@basetenlabs/sandbox", "undici"] };
export default config;
