# Summarize a screen: per candidate, whether a full Lean answer passed, partial lemmas, tokens.
import json, re, sys, urllib.request, glob, os
tag = sys.argv[1]; api = os.environ.get("API_URL", "http://127.0.0.1:3001")
rows = []
logs = os.path.join(os.path.dirname(__file__), "local", "logs", tag)
for log in sorted(glob.glob(os.path.join(logs, "*.log"))):
    qid = os.path.basename(log)[:-4]; t = open(log).read()
    m = re.search(r"run (run_\w+)", t); end = re.search(r"^(done|stopped|failed): (.*)$", t, re.M)
    row = {"id": qid, "run": m and m.group(1), "end": end and end.group(0)[:120]}
    if m:
        try:
            j = json.load(urllib.request.urlopen(f"{api}/api/runs/{m.group(1)}"))
            b = j.get("board", [])
            row["posts"] = len(b)
            row["lean"] = [c.get("check_status") for c in b if c.get("code_kind") == "lean"]
            row["solved"] = any(c.get("code_kind") == "lean" and c.get("check_status") == "passed" for c in b)
            row["titles"] = [c["title"][:70] for c in b]
        except Exception as e: row["err"] = str(e)[:80]
    tk = re.search(r"\((\d+) tokens", t); row["tokens"] = int(tk.group(1)) if tk else None
    rows.append(row)
for r in rows: print(json.dumps(r))
