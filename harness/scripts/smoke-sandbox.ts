// Verifies Baseten runs code, reports failures, and what outbound access agent code has.
export {};
process.loadEnvFile(".env.local");
const { runPython } = await import("../lib/sandbox.ts");
console.log(await runPython("print(sum(range(10)))"));
console.log(await runPython("assert 1 == 2"));
console.log(await runPython(`
import urllib.request, socket
for u in ("https://example.com","http://example.com"):
    try: print(u, urllib.request.urlopen(u, timeout=8).status)
    except Exception as e: print(u, "blocked:", type(e).__name__, e)
try:
    s = socket.create_connection(("1.1.1.1", 443), timeout=8); print("raw socket OPEN"); s.close()
except Exception as e: print("raw socket blocked:", e)
import importlib.util
import os; print("uid", os.getuid())
print({m: bool(importlib.util.find_spec(m)) for m in ("sympy","numpy","networkx","z3","ortools")})
`));
