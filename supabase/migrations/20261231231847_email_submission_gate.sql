-- Start in read-only mode. Open submissions only after configuring email codes.
revoke insert (kind, target_id, title, doi, notes)
    on public.community_submissions from authenticated;

alter policy "Submit for review" on public.community_submissions
    with check (
        user_id = (select auth.uid()) and status = 'pending'
        and ((select auth.jwt()) ->> 'is_anonymous') is distinct from 'true'
        and nullif((select auth.jwt()) ->> 'email', '') is not null
    );

-- The reader follows the actual database grants, without a second deployment flag.
create function public.community_submissions_open()
returns boolean
language sql
stable
security invoker
set search_path = ''
as $$
    select bool_and(pg_catalog.has_column_privilege(
        'authenticated', 'public.community_submissions', field, 'INSERT'
    ))
    from unnest(array['kind', 'target_id', 'title', 'doi', 'notes']) as fields(field);
$$;

revoke execute on function public.community_submissions_open() from public, anon, authenticated;
grant execute on function public.community_submissions_open() to anon, authenticated;
