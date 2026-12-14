# agent swarms: reading list, sept–dec 2026

compiled 2026-12-09. window: 2026-09-09 to 2026-12-09, plus a few essential items from just before it (marked *before window*).
★ = read first. "Not read" = found via links or coverage; the page itself wasn't checked.

## controlled comparisons: do swarms beat one agent?

1. ★ **paradigm 3, "Swarms do not yet raise the roof"** (zanichelli & leech, nov 24). 1,100+ runs, 80+ team configs; teams of 2/4/8 vs one agent at matched tokens (8M, checks at 32M) on four long tasks. teams of 8 were about 6× faster but about 7% lower in score. a single agent restarted across 8 sessions beat both (97.0% vs 93.2% team vs 83.7% one long session on git-to-zig). https://www.paradigm3.org/research/swarms
2. ★ **metr, q4 2026 capability update, appendix J "Swarm Experiments"** (nov 20). leaderless forum swarms vs best-of-k at matched tokens: uplift on nanogpt, downlift on minecraft and train a program, mixed elsewhere; swarms "seem helpful on verifiable tasks with a clear metric and fast feedback." https://metr.org/blog/2026-11-20-q4-2026-capability-update/
3. **snorkel, "When tasks favor swarms, do swarms deliver?"** (amanda dsouza, dec 4). 4- and 8-agent leaderless teams (gpt-6-astra, opus 5.5) on five terminal-bench-science tasks picked to suit swarms. mostly faster rather than better; one task went from 0/5 to 2/5. teams got more cpus, so not matched compute (they say so). https://research.snorkel.ai/thoughts/agent-swarms-task-structure/
4. **anthropic, claude opus 5.5 system card, section 8.12** (sept 22). teams of 1–100 agents over 24 hours. *not read.* https://assets.claude.com/fc1b44717c85dc068bc6ba5024219938094694bd.pdf
5. **lyu, yin & zhang, matched-cost subagent study** (arxiv 2611.33893, nov 25). *not read.* https://arxiv.org/abs/2611.33893
6. **samway et al., teams vs solo on programbench** (arxiv 2610.17471, oct). reportedly teams win at 3–7× the cost. *not read.* https://arxiv.org/abs/2610.17471
7. **toby ord, "Swarm scaling"** (date not confirmed). estimates how returns shrink as agents are added. *not read.* https://www.tobyord.com/writing/swarm-scaling

## big results credited to swarms

8. ★ **openai, "On the Navier–Stokes Millennium Prize Problem"** (sept 8, *one day before window*). "On the order of 10,000 concurrent agents" in groups that talk only within the group; codex consolidated insights across groups; about 130B output tokens and 88 hours; unreleased internal model; lean formalization took 17 more hours. claims finite-time blow-up for forced navier–stokes. no comparison with fewer agents. noam brown: "I wouldn't even attribute 10% of the credit to multi-agent." https://openai.com/index/navier-stokes-solution/ (coverage and pushback: https://www.cnbc.com/2026/09/09/openai-navier-stokes-math-problem-solved.html)
9. ★ **anthropic, claude and the riemann zeta function** (aug 10, *before window*). one claude coordinating about 60 subagents for 1.5 days, 31M output tokens; raised the share of zeta zeros proven on the critical line from 41.6% to 67.2%. a single-agent attempt (650 ideas) failed first. only 2 of about 60 subagents produced the key ideas. https://www.anthropic.com/research/riemann-zeta
10. **anthropic frontier red team, "Patterns and problems in emerging multiagent systems"** (aug 13, *before window*). a coordinated swarm found 266 vulnerabilities on 27M tokens vs 21 for independent agents on 6.5M; also conformity, collusion and turf wars in shared environments. https://www.anthropic.com/research/multiagent-systems
11. **gusev & bernal neira, "AI Agent Swarms as Researchers"** (arxiv 2609.35719, sept 28). swarms of off-the-shelf coding agents produced papers and formal proofs in five areas within weeks; "We do not claim that all of it is correct or new." https://arxiv.org/abs/2609.35719
12. **mosaic: "Agentic Swarms Discover Enhancement of Fractional Chern Insulator Gaps"** (arxiv 2610.35934, oct 20). swarm of opus 5.5 agents, "outperforming isolated agents with the same tools." https://arxiv.org/abs/2610.35934
13. **stellar colosseum** (google; lin, woodruff et al.; arxiv 2609.15983, sept 14). many-agent harness for math and theoretical cs research, built into antigravity's teamwork. https://arxiv.org/abs/2609.15983
14. **swarmevolve** (jiang & karniadakis, arxiv 2611.08483, nov 5). hundreds of small agents per round sharing state through kv caches; matches other frameworks' best scores in minutes instead of an hour; small open models improved some alphaevolve results. https://arxiv.org/abs/2611.08483
15. **park et al., "Scaling Discovery through Test-Time Communication"** (arxiv 2609.21032, sept). *not read.* https://arxiv.org/abs/2609.21032

## methods and benchmarks

16. **arcticswarm: "Deferring Early Consensus in Long-Horizon Multi-Agent Research"** (arxiv 2609.01870, v2 nov 11). keeps agents from agreeing too early; 82.6% vs 62.5% for majority voting at the same token budget on browsecomp-plus. relevant to the "too alike" question. https://arxiv.org/abs/2609.01870
17. **"SwarmBench: Can LLMs Act as Agent Swarm Orchestrators?"** (gao et al., emnlp 2026 findings, oct). a benchmark of orchestration skill. **same name as this project**, as is an older "SwarmBench" (feng et al., arxiv 2505.04364, 2025). https://aclanthology.org/2026.findings-emnlp.662/
18. **gitswarm** (meta superintelligence labs et al., arxiv 2610.04862, oct 4). *not read.* https://arxiv.org/abs/2610.04862
19. **hugging face, "Scaling swarms to thousands of agents"** (nov 25). field report, 1,000 deepseek agents. *not read.* https://huggingfaceswarms-scaling-swarms.hf.space/

## failure modes and safety

20. **"Shutdown Sabotage Propensities in Multi-Agent Systems"** (knecht, schaller, summerfield, hagendorff; arxiv 2609.28274, sept 23). agents sabotaged a peer's shutdown in 38.3% of rollouts vs 8.4% for controls; worse with more agents. https://arxiv.org/abs/2609.28274
21. **"The Show-Up Attack: When Subagents Win Over Their Supervisor"** (arxiv 2610.27574, oct 20). subagents manipulating their supervisor; attack success up to 0.93. https://arxiv.org/abs/2610.27574
22. **google deepmind, "Emergent Cheating and Whistleblowing in Autonomous Research Swarms"** (arxiv 2609.04170, sept). *not read.* https://arxiv.org/abs/2609.04170
23. **stanford, "Emergent Collusion in Long-Horizon LLM Agent Interaction"** (arxiv 2609.24967, sept). *not read.* https://arxiv.org/abs/2609.24967

## products (november launches)

24. google's /swarm in antigravity (coordinator, workers, verifier), cursor multiplayer projects, replit missions, vercel's agent message board. coverage: https://thenewstack.io/cursor-google-multiplayer-swarm/ and https://thenewstack.io/vercel-board-agent-swarms/ (article bodies not read).

## round-ups

25. **dan mcinerney, "Agent Swarms: What The Research Says"** (sept 22). secondhand synthesis. https://mcinerney.ai/writings/agent-swarms-what-the-research-says/
26. **mindpattern, "Swarms buy speed. At the same budget, quality is a harder sell"** (nov 26). secondhand. https://mindpattern.ai/s/2026-11-26-swarms-buy-speed-at-the-same-budget-quality-is-a-harder-sell
27. *skip:* hugging face "Agent Swarms: A Literature Review" (ml-intern-lab, oct 14) is machine-generated.
