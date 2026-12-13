create table if not exists questions (
  id text primary key, source text not null, title text not null, statement text not null,
  source_url text not null, refs text[] not null default '{}', tags text[] not null default '{}',
  status text not null, -- open | claimed (formal proof exists, not yet human-confirmed) | solved | undecidable | unknown
  upstream_status text, lean_module text, lean_theorem text, lean_source text, lean_kind text,
  license text not null, upstream_rev text not null
);
create table if not exists runs (
  id text primary key, question_id text not null references questions(id),
  status text not null default 'running' check (status in ('running','done','stopped','failed')),
  round int not null default 0, config jsonb not null, stop_reason text, summary text,
  follow_ups jsonb not null default '[]', tokens bigint not null default 0,
  started_at timestamptz not null default now(), ended_at timestamptz
);
create table if not exists contributions (
  id text primary key, run_id text not null references runs(id), question_id text not null references questions(id),
  round int not null, agent text not null, role text not null,
  kind text not null check (kind in ('plan','claim','lemma','partial_result','proof','counterexample','literature','objection','dead_end','follow_up')),
  title text not null, body text not null, builds_on text[] not null default '{}', objects_to text references contributions(id),
  code_kind text check (code_kind in ('python','lean')), code text, created_at timestamptz not null default now()
);
create index if not exists contributions_run on contributions(run_id, created_at);
create table if not exists checks (
  id text primary key, contribution_id text not null references contributions(id),
  method text not null check (method in ('python','lean')),
  status text not null check (status in ('passed','lemma','failed','error','unavailable')),
  output text not null, created_at timestamptz not null default now()
);
create index if not exists checks_contribution on checks(contribution_id);
alter table checks drop constraint if exists checks_status_check;
alter table checks add constraint checks_status_check check (status in ('passed','lemma','failed','error','unavailable'));
alter table questions add column if not exists plain_title text;
alter table questions add column if not exists plain text;
alter table questions add column if not exists why text;
alter table contributions add column if not exists takeaway text;
alter table runs add column if not exists report jsonb;
-- Puzzle answers submitted to our checkers for "improve the number" problems.
create table if not exists submissions (
  id text primary key, run_id text not null references runs(id), round int not null, agent text not null,
  valid boolean not null, score double precision, reason text not null, candidate text, created_at timestamptz not null default now()
);
create index if not exists submissions_run on submissions(run_id, created_at);
-- Supabase serves the public schema over its Data API. RLS with no policies plus revoked grants keeps
-- anon/authenticated out; the server's Postgres role owns the tables and is unaffected. Writes go only through the SWARM_KEY-gated API.
alter table questions enable row level security;
alter table runs enable row level security;
alter table contributions enable row level security;
alter table checks enable row level security;
alter table submissions enable row level security;
do $$ declare r text; begin foreach r in array array['anon','authenticated'] loop if exists (select 1 from pg_roles where rolname = r) then execute format('revoke all on questions, runs, contributions, checks, submissions from %I', r); end if; end loop; end $$;
