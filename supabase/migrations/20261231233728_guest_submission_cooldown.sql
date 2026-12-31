-- Visitors can read approved suggestions and call one rate-limited RPC.
-- Keep old author references intact, but do not attach accounts to guest posts.
alter table public.community_submissions
    alter column user_id drop not null,
    alter column user_id drop default;
drop policy "Submit for review" on public.community_submissions;
drop policy "Read approved and own submissions" on public.community_submissions;
alter policy "Read approved suggestions" on public.community_submissions to anon, authenticated;
revoke insert (kind, target_id, title, doi, notes)
    on public.community_submissions from public, anon, authenticated;

create extension if not exists pgcrypto with schema extensions;
create schema nexus_private;
revoke all on schema nexus_private from public, anon, authenticated;
grant usage on schema nexus_private to anon, authenticated;

-- Store no raw addresses and no link from a cooldown to a submission.
create table nexus_private.ip_secret (
    singleton boolean primary key default true check (singleton),
    secret bytea not null default extensions.gen_random_bytes(32)
);
create table nexus_private.cooldowns (
    ip_key bytea primary key,
    next_allowed timestamptz not null
);
create index cooldown_expiration on nexus_private.cooldowns (next_allowed);
revoke all on nexus_private.ip_secret, nexus_private.cooldowns from public, anon, authenticated;
alter table nexus_private.ip_secret enable row level security;
alter table nexus_private.cooldowns enable row level security;
insert into nexus_private.ip_secret default values;

-- Only this private function can write the cooldown and the pending post.
-- The hosted Supabase gateway sets CF-Connecting-IP. Never accept an IP argument
-- or fall back to a client-controlled X-Forwarded-For value.
create function nexus_private.submit_community(
    kind text, title text, doi text, notes text, target_id text
) returns void
language plpgsql volatile security definer
set search_path = ''
as $$
declare
    raw_ip text := nullif(current_setting('request.headers', true), '')::jsonb ->> 'cf-connecting-ip';
    client_ip inet;
    fingerprint bytea;
    wait_seconds integer;
begin
    if not public.community_submissions_open() then
        raise insufficient_privilege using message = 'Submissions are closed.';
    end if;
    if raw_ip is null or raw_ip ~ '[/,[:space:]]' or not pg_input_is_valid(raw_ip, 'inet') then
        raise sqlstate 'PT503' using message = 'Cannot determine the visitor address.';
    end if;
    client_ip := raw_ip::inet;
    if client_ip <<= '::ffff:0:0/96'::inet then
        client_ip := '0.0.0.0'::inet + (client_ip - '::ffff:0:0'::inet);
    end if;
    select extensions.hmac(convert_to(host(client_ip), 'UTF8'), secret, 'sha256')
        into strict fingerprint from nexus_private.ip_secret;

    -- An atomic upsert serializes simultaneous requests for this IP. Rejected
    -- requests never extend the window. An invalid post rolls the upsert back.
    insert into nexus_private.cooldowns as c (ip_key, next_allowed)
        values (fingerprint, clock_timestamp() + interval '60 seconds')
        on conflict (ip_key) do update
            set next_allowed = clock_timestamp() + interval '60 seconds'
            where c.next_allowed <= clock_timestamp();
    if not found then
        select greatest(1, ceil(extract(epoch from (next_allowed - clock_timestamp()))))
            into wait_seconds from nexus_private.cooldowns where ip_key = fingerprint;
        raise sqlstate 'PT429' using message = 'One submission per IP every 60 seconds.',
            detail = wait_seconds::text;
    end if;

    insert into public.community_submissions (kind, title, doi, notes, target_id, status)
        values ($1, $2, $3, $4, $5, 'pending');

    -- Bound cleanup work and skip keys locked by other writers.
    delete from nexus_private.cooldowns where ip_key in (
        select ip_key from nexus_private.cooldowns
        where next_allowed <= statement_timestamp()
        order by next_allowed limit 100 for update skip locked
    );
end;
$$;

create function public.submit_community(
    kind text, title text, doi text, notes text, target_id text
) returns void
language sql volatile security invoker
set search_path = ''
as $$
    select nexus_private.submit_community($1, $2, $3, $4, $5);
$$;

revoke execute on function nexus_private.submit_community(text,text,text,text,text),
    public.submit_community(text,text,text,text,text) from public, anon, authenticated;
grant execute on function nexus_private.submit_community(text,text,text,text,text),
    public.submit_community(text,text,text,text,text) to anon, authenticated;

create or replace function public.community_submissions_open()
returns boolean
language sql stable security invoker
set search_path = ''
as $$
    select has_function_privilege('anon', 'public.submit_community(text,text,text,text,text)', 'execute');
$$;
