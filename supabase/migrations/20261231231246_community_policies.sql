-- Give each role one read policy and compute the caller claims once per statement.
alter policy "Read approved suggestions" on public.community_submissions to anon;
alter policy "Read own submissions" on public.community_submissions
    using (status = 'approved' or user_id = (select auth.uid()));
alter policy "Read own submissions" on public.community_submissions
    rename to "Read approved and own submissions";
alter policy "Submit for review" on public.community_submissions
    with check (
        user_id = (select auth.uid()) and status = 'pending'
        and ((select auth.jwt()) ->> 'is_anonymous') is distinct from 'true'
    );
