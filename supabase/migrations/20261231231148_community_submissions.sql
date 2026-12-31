-- Only reader suggestions belong here. The research branch owns the publication.
create table public.community_submissions (
    id uuid primary key default gen_random_uuid(),
    user_id uuid not null default auth.uid() references auth.users(id) on delete cascade,
    kind text not null default 'paper' check (kind in ('paper', 'theorem', 'numerical', 'correction', 'comment')),
    target_id text check (char_length(target_id) between 1 and 255 and target_id !~ '[[:space:][:cntrl:]]'),
    title text not null check (
        char_length(title) between 1 and 300 and title !~ '^[[:space:]]|[[:space:]]$|[[:cntrl:]]'
    ),
    doi text check (char_length(doi) <= 255 and doi ~ '^10\.[0-9]{4,9}/[^[:space:][:cntrl:]]+$'),
    notes text not null default '' check (char_length(notes) <= 2000),
    status text not null default 'pending' check (status in ('pending', 'approved', 'rejected', 'integrated')),
    research_id text,
    created_at timestamptz not null default now(),
    -- Only the research branch can establish whether the target exists.
    constraint community_submission_fields check (
        (kind = 'paper' and target_id is null and doi is not null)
        or (kind <> 'paper' and target_id is not null and notes ~ '[^[:space:][:cntrl:]]')
    )
);

-- A pending request must not reveal the existence of another reader's private request.
create unique index community_one_pending_per_reader
    on public.community_submissions (user_id, lower(doi)) where kind = 'paper' and status = 'pending';
create unique index community_one_accepted_per_doi
    on public.community_submissions (lower(doi)) where kind = 'paper' and status in ('approved', 'integrated');
create index community_public_feed
    on public.community_submissions (created_at desc) where status = 'approved';
create index community_reader_history
    on public.community_submissions (user_id, created_at desc);

alter table public.community_submissions enable row level security;
revoke all on public.community_submissions from public, anon, authenticated;
grant select (id, kind, target_id, title, doi, notes, status, created_at)
    on public.community_submissions to anon, authenticated;
grant insert (kind, target_id, title, doi, notes)
    on public.community_submissions to authenticated;

create policy "Read approved suggestions"
    on public.community_submissions for select to anon, authenticated
    using (status = 'approved');

create policy "Read own submissions"
    on public.community_submissions for select to authenticated
    using (user_id = (select auth.uid()));

create policy "Submit for review"
    on public.community_submissions for insert to authenticated
    with check (
        user_id = (select auth.uid()) and status = 'pending'
        and (select auth.jwt() ->> 'is_anonymous') is distinct from 'true'
    );
