#!/usr/bin/env python3
"""Fetch study1 runs for the two memory-check problems from the local harness server (read-only GETs).
Saves run JSON (with board) and the best candidate per run under agent_runs/. Never prints the key."""
import json, os, sys, urllib.request
ENV = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../harness/.env.local")
API = "http://127.0.0.1:3001"
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "agent_runs")
PROBLEMS = {"sb-kissing-11", "sb-degree-diameter-5-3"}

def key():
    for line in open(ENV):
        line = line.strip()
        if line.startswith("SWARM_KEY="):
            return line.split("=", 1)[1].strip().strip('"').strip("'")
    sys.exit("SWARM_KEY not found")

K = key()
def get(path):
    req = urllib.request.Request(API + path, headers={"authorization": "Bearer " + K})
    with urllib.request.urlopen(req, timeout=60) as r:
        return json.load(r)

os.makedirs(OUT, exist_ok=True)
runs = get("/api/runs?experiment=study1")
runs = runs.get("runs", runs) if isinstance(runs, dict) else runs
for r in runs:
    if r.get("question_id") not in PROBLEMS:
        continue
    rid = r["id"]
    full = get(f"/api/runs/{rid}")
    subs = get(f"/api/runs/{rid}/submissions")
    setup = (full.get("config") or {}).get("setup")
    tag = f"{r['question_id']}__{setup}__{rid}"
    json.dump(full, open(os.path.join(OUT, tag + ".run.json"), "w"), indent=1)
    cand = subs.pop("best_candidate", None)
    json.dump(subs, open(os.path.join(OUT, tag + ".subs.json"), "w"), indent=1)
    if cand:
        open(os.path.join(OUT, tag + ".best.json"), "w").write(cand)
    print(tag, full.get("status"), "round", full.get("round"), "best", subs.get("best"), "subs", subs.get("submissions"), "valid", subs.get("valid"), "board", len(full.get("board") or []))
