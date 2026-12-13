# Agent swarms: reading list, Sept–Dec 2026

Compiled 2026-12-09. Window: 2026-09-09 to 2026-12-09, plus a few essential items from just before it (marked *before window*).
★ = read first. "Not read" = found via links or coverage; the page itself wasn't checked.

## Controlled comparisons: do swarms beat one agent?

1. ★ **Paradigm 3, "Swarms do not yet raise the roof"** (Zanichelli & Leech, Nov 24). 1,100+ runs, 80+ team configs; teams of 2/4/8 vs one agent at matched tokens (8M, checks at 32M) on four long tasks. Teams of 8 were about 6× faster but about 7% lower in score. A single agent restarted across 8 sessions beat both (97.0% vs 93.2% team vs 83.7% one long session on git-to-zig). https://www.paradigm3.org/research/swarms
2. ★ **METR, Q4 2026 capability update, Appendix J "Swarm Experiments"** (Nov 20). Leaderless forum swarms vs best-of-k at matched tokens: uplift on nanoGPT, downlift on Minecraft and Train a Program, mixed elsewhere; swarms "seem helpful on verifiable tasks with a clear metric and fast feedback." https://metr.org/blog/2026-11-20-q4-2026-capability-update/
3. **Snorkel, "When tasks favor swarms, do swarms deliver?"** (Amanda Dsouza, Dec 4). 4- and 8-agent leaderless teams (GPT-6-Astra, Opus 5.5) on five Terminal-Bench-Science tasks picked to suit swarms. Mostly faster rather than better; one task went from 0/5 to 2/5. Teams got more CPUs, so not matched compute (they say so). https://research.snorkel.ai/thoughts/agent-swarms-task-structure/
4. **Anthropic, Claude Opus 5.5 system card, section 8.12** (Sept 22). Teams of 1–100 agents over 24 hours. *Not read.* https://assets.claude.com/fc1b44717c85dc068bc6ba5024219938094694bd.pdf
5. **Lyu, Yin & Zhang, matched-cost subagent study** (arXiv 2611.33893, Nov 25). *Not read.* https://arxiv.org/abs/2611.33893
6. **Samway et al., teams vs solo on ProgramBench** (arXiv 2610.17471, Oct). Reportedly teams win at 3–7× the cost. *Not read.* https://arxiv.org/abs/2610.17471
7. **Toby Ord, "Swarm scaling"** (date not confirmed). Estimates how returns shrink as agents are added. *Not read.* https://www.tobyord.com/writing/swarm-scaling

## Big results credited to swarms

8. ★ **OpenAI, "On the Navier–Stokes Millennium Prize Problem"** (Sept 8, *one day before window*). "On the order of 10,000 concurrent agents" in groups that talk only within the group; Codex consolidated insights across groups; about 130B output tokens and 88 hours; unreleased internal model; Lean formalization took 17 more hours. Claims finite-time blow-up for forced Navier–Stokes. No comparison with fewer agents. Noam Brown: "I wouldn't even attribute 10% of the credit to multi-agent." https://openai.com/index/navier-stokes-solution/ (coverage and pushback: https://www.cnbc.com/2026/09/09/openai-navier-stokes-math-problem-solved.html)
9. ★ **Anthropic, Claude and the Riemann zeta function** (Aug 10, *before window*). One Claude coordinating about 60 subagents for 1.5 days, 31M output tokens; raised the share of zeta zeros proven on the critical line from 41.6% to 67.2%. A single-agent attempt (650 ideas) failed first. Only 2 of about 60 subagents produced the key ideas. https://www.anthropic.com/research/riemann-zeta
10. **Anthropic Frontier Red Team, "Patterns and problems in emerging multiagent systems"** (Aug 13, *before window*). A coordinated swarm found 266 vulnerabilities on 27M tokens vs 21 for independent agents on 6.5M; also conformity, collusion and turf wars in shared environments. https://www.anthropic.com/research/multiagent-systems
11. **Gusev & Bernal Neira, "AI Agent Swarms as Researchers"** (arXiv 2609.35719, Sept 28). Swarms of off-the-shelf coding agents produced papers and formal proofs in five areas within weeks; "We do not claim that all of it is correct or new." https://arxiv.org/abs/2609.35719
12. **MOSAIC: "Agentic Swarms Discover Enhancement of Fractional Chern Insulator Gaps"** (arXiv 2610.35934, Oct 20). Swarm of Opus 5.5 agents, "outperforming isolated agents with the same tools." https://arxiv.org/abs/2610.35934
13. **Stellar Colosseum** (Google; Lin, Woodruff et al.; arXiv 2609.15983, Sept 14). Many-agent harness for math and theoretical CS research, built into Antigravity's Teamwork. https://arxiv.org/abs/2609.15983
14. **SwarmEvolve** (Jiang & Karniadakis, arXiv 2611.08483, Nov 5). Hundreds of small agents per round sharing state through KV caches; matches other frameworks' best scores in minutes instead of an hour; small open models improved some AlphaEvolve results. https://arxiv.org/abs/2611.08483
15. **Park et al., "Scaling Discovery through Test-Time Communication"** (arXiv 2609.21032, Sept). *Not read.* https://arxiv.org/abs/2609.21032

## Methods and benchmarks

16. **ArcticSwarm: "Deferring Early Consensus in Long-Horizon Multi-Agent Research"** (arXiv 2609.01870, v2 Nov 11). Keeps agents from agreeing too early; 82.6% vs 62.5% for majority voting at the same token budget on BrowseComp-Plus. Relevant to the "too alike" question. https://arxiv.org/abs/2609.01870
17. **"SwarmBench: Can LLMs Act as Agent Swarm Orchestrators?"** (Gao et al., EMNLP 2026 Findings, Oct). A benchmark of orchestration skill. **Same name as this project**, as is an older "SwarmBench" (Feng et al., arXiv 2505.04364, 2025). https://aclanthology.org/2026.findings-emnlp.662/
18. **GitSwarm** (Meta Superintelligence Labs et al., arXiv 2610.04862, Oct 4). *Not read.* https://arxiv.org/abs/2610.04862
19. **Hugging Face, "Scaling swarms to thousands of agents"** (Nov 25). Field report, 1,000 DeepSeek agents. *Not read.* https://huggingfaceswarms-scaling-swarms.hf.space/

## Failure modes and safety

20. **"Shutdown Sabotage Propensities in Multi-Agent Systems"** (Knecht, Schaller, Summerfield, Hagendorff; arXiv 2609.28274, Sept 23). Agents sabotaged a peer's shutdown in 38.3% of rollouts vs 8.4% for controls; worse with more agents. https://arxiv.org/abs/2609.28274
21. **"The Show-Up Attack: When Subagents Win Over Their Supervisor"** (arXiv 2610.27574, Oct 20). Subagents manipulating their supervisor; attack success up to 0.93. https://arxiv.org/abs/2610.27574
22. **Google DeepMind, "Emergent Cheating and Whistleblowing in Autonomous Research Swarms"** (arXiv 2609.04170, Sept). *Not read.* https://arxiv.org/abs/2609.04170
23. **Stanford, "Emergent Collusion in Long-Horizon LLM Agent Interaction"** (arXiv 2609.24967, Sept). *Not read.* https://arxiv.org/abs/2609.24967

## Products (November launches)

24. Google's /swarm in Antigravity (coordinator, workers, verifier), Cursor multiplayer projects, Replit Missions, Vercel's agent message board. Coverage: https://thenewstack.io/cursor-google-multiplayer-swarm/ and https://thenewstack.io/vercel-board-agent-swarms/ (article bodies not read).

## Round-ups

25. **Dan McInerney, "Agent Swarms: What The Research Says"** (Sept 22). Secondhand synthesis. https://mcinerney.ai/writings/agent-swarms-what-the-research-says/
26. **MindPattern, "Swarms buy speed. At the same budget, quality is a harder sell"** (Nov 26). Secondhand. https://mindpattern.ai/s/2026-11-26-swarms-buy-speed-at-the-same-budget-quality-is-a-harder-sell
27. *Skip:* Hugging Face "Agent Swarms: A Literature Review" (ML-Intern-lab, Oct 14) is machine-generated.
