begin isolation level repeatable read;
create extension if not exists pgtap with schema extensions;
set local search_path = public, extensions;
select plan(51);

-- Track only test IPs. Never reset or shorten a real visitor's cooldown.
create temporary table prior_keys on commit drop as select ip_key from nexus_private.cooldowns;
create temporary view test_cooldowns as
    select * from nexus_private.cooldowns where ip_key not in (select ip_key from prior_keys);

-- Both grant changes and fixture data roll back at the end of this file.
revoke execute on function public.submit_community(text, text, text, text, text) from anon, authenticated;
set local role anon;
set local request.jwt.claims = '{}';
set local request.headers = '{"cf-connecting-ip":"192.0.2.1"}';
select is(public.community_submissions_open(), false, 'Visitors see that submissions are closed');
select throws_ok(
    $$select submit_community('paper', 'Nexus TAP 451cb6 closed', '10.99999/nexus-tap-451cb6', '', null)$$,
    '42501', null, 'The closed gate blocks the submission function'
);
select throws_ok(
    $$select nexus_private.submit_community('comment', 'Nexus TAP 451cb6 closed', null, 'Test', 'N3')$$,
    '42501', null, 'The private helper also respects the closed gate'
);

reset role;
grant execute on function public.submit_community(text, text, text, text, text) to anon, authenticated;
set local role anon;
select is(public.community_submissions_open(), true, 'Visitors see that submissions are open');
select throws_ok(
    $$insert into community_submissions(title, doi) values ('Nexus TAP 451cb6 bypass', '10.99999/nexus-tap-451cb6')$$,
    '42501', null, 'Visitors cannot insert directly'
);
select throws_ok(
    $$update community_submissions set status = 'approved' where title = 'Nexus TAP 451cb6 paper'$$,
    '42501', null, 'Visitors cannot approve a submission'
);
select throws_ok(
    $$delete from community_submissions where title = 'Nexus TAP 451cb6 paper'$$,
    '42501', null, 'Visitors cannot delete submissions'
);
select throws_ok(
    $$select * from nexus_private.cooldowns$$,
    '42501', null, 'Visitors cannot inspect IP keys or cooldown timestamps'
);
select throws_ok(
    $$select secret from nexus_private.ip_secret$$,
    '42501', null, 'Visitors cannot read the HMAC secret'
);
select throws_ok(
    $$select user_id from community_submissions$$,
    '42501', null, 'Visitors cannot read legacy author IDs'
);

set local request.headers = '{"x-forwarded-for":"192.0.2.1"}';
select throws_ok(
    $$select submit_community('paper', 'Nexus TAP 451cb6 missing', '10.99999/nexus-tap-451cb6', '', null)$$,
    'PT503', null, 'X-Forwarded-For cannot replace a missing gateway IP'
);
set local request.headers = '{"cf-connecting-ip":"not-an-ip"}';
select throws_ok(
    $$select submit_community('paper', 'Nexus TAP 451cb6 invalid', '10.99999/nexus-tap-451cb6', '', null)$$,
    'PT503', null, 'A malformed gateway IP fails closed'
);

-- Use the same address throughout validation. A failed request must not start the timer.
set local request.headers = '{"cf-connecting-ip":"192.0.2.1"}';
select throws_ok(
    $$select submit_community('paper', 'Nexus TAP 451cb6 URL', 'https://doi.org/10.99999/nexus-tap-451cb6', '', null)$$,
    '23514', null, 'The database requires a bare DOI'
);
select throws_ok(
    $$select submit_community('paper', ' ', '10.99999/nexus-tap-451cb6', '', null)$$,
    '23514', null, 'The database rejects a blank title'
);
select throws_ok(
    $$select submit_community('paper', 'Nexus TAP 451cb6 missing DOI', null, '', null)$$,
    '23514', null, 'A new paper requires a DOI'
);
select throws_ok(
    $$select submit_community('paper', 'Nexus TAP 451cb6 target', '10.99999/nexus-tap-451cb6', '', 'N3')$$,
    '23514', null, 'A new paper cannot target an existing item'
);
select throws_ok(
    $$select submit_community('unknown', 'Nexus TAP 451cb6 type', null, 'Message', 'N3')$$,
    '23514', null, 'Unknown submission kinds are invalid'
);
select throws_ok(
    $$select submit_community('comment', 'Nexus TAP 451cb6 missing ID', null, 'Message', null)$$,
    '23514', null, 'A comment requires a target'
);
select throws_ok(
    $$select submit_community('theorem', 'Nexus TAP 451cb6 blank ID', null, 'Statement', ' ')$$,
    '23514', null, 'A target cannot be blank'
);
select throws_ok(
    $$select submit_community('correction', 'Nexus TAP 451cb6 whitespace', null, E'\t\n ', 'N3-t3-10@1')$$,
    '23514', null, 'A correction requires an explanation'
);
reset role;
select is_empty($$select ip_key from test_cooldowns$$, 'Invalid drafts consume no cooldown');

set local role anon;
select lives_ok(
    $$select submit_community('paper', 'Nexus TAP 451cb6 paper', '10.99999/nexus-tap-451cb6', 'Test notes', null)$$,
    'A visitor can submit a paper without signing in'
);
select is_empty(
    $$select id from community_submissions where title = 'Nexus TAP 451cb6 paper'$$,
    'Visitors cannot read a pending paper'
);
set local request.headers = '{"cf-connecting-ip":"192.0.2.1","x-forwarded-for":"198.51.100.44"}';
select throws_ok(
    $$select submit_community('comment', 'Nexus TAP 451cb6 retry', null, 'Message', 'N3')$$,
    'PT429', null, 'The limit covers every kind and ignores changes to X-Forwarded-For'
);
set local request.headers = '{"cf-connecting-ip":"::ffff:192.0.2.1"}';
select throws_ok(
    $$select submit_community('comment', 'Nexus TAP 451cb6 mapped', null, 'Message', 'N3')$$,
    'PT429', null, 'An IPv4 address and its mapped IPv6 form share a cooldown'
);

set local role authenticated;
set local request.headers = '{"cf-connecting-ip":"192.0.2.1"}';
set local request.jwt.claims = '{"sub":"919e4714-9c68-42e2-af6f-000000000001","role":"authenticated"}';
select is(public.community_submissions_open(), true, 'Signed-in readers see the same gate');
select throws_ok(
    $$select submit_community('theorem', 'Nexus TAP 451cb6 login', null, 'Statement', 'N3')$$,
    'PT429', null, 'Signing in does not reset the IP limit'
);
select throws_ok(
    $$insert into community_submissions(title, doi) values ('Nexus TAP 451cb6 login bypass', '10.99999/nexus-tap-451cb6')$$,
    '42501', null, 'Signing in does not grant direct insert access'
);
select throws_ok(
    $$update community_submissions set status = 'approved' where title = 'Nexus TAP 451cb6 paper'$$,
    '42501', null, 'Signed-in readers cannot approve a submission'
);
select throws_ok(
    $$delete from community_submissions where title = 'Nexus TAP 451cb6 paper'$$,
    '42501', null, 'Signed-in readers cannot delete submissions'
);
select throws_ok(
    $$select * from nexus_private.cooldowns$$,
    '42501', null, 'Signed-in readers cannot inspect cooldowns'
);

reset role;
select is(
    (select count(*) from test_cooldowns), 1::bigint, 'All requests from one IP share a single key'
);
select is(
    (select ip_key from test_cooldowns),
    (select extensions.hmac(convert_to('192.0.2.1', 'UTF8'), secret, 'sha256') from nexus_private.ip_secret),
    'The cooldown key is the server-side HMAC of the canonical address'
);
select is(
    (select count(*) from information_schema.columns
        where table_schema = 'nexus_private' and table_name = 'cooldowns'
            and column_name not in ('ip_key', 'next_allowed')),
    0::bigint, 'The rate table has no extra fields for raw addresses or post identifiers'
);
select is(
    (select next_allowed between now() + interval '60 seconds' and clock_timestamp() + interval '60 seconds'
        from test_cooldowns),
    true, 'The next allowed time is 60 seconds after submission'
);
select is(
    (select count(*) from community_submissions where title like 'Nexus TAP 451cb6 %'),
    1::bigint, 'Blocked requests leave no extra submissions'
);
-- Move only the simulated IP to its deadline instead of waiting a minute.
update nexus_private.cooldowns set next_allowed = now() where ip_key = (select ip_key from test_cooldowns);
set local role authenticated;
select lives_ok(
    $$select submit_community('theorem', 'Nexus TAP 451cb6 theorem', null, 'Statement', 'N3')$$,
    'A signed-in reader can submit at the deadline'
);
select is_empty(
    $$select id from community_submissions where title like 'Nexus TAP 451cb6 %'$$,
    'Signing in does not reveal pending submissions, including the current submission'
);
set local request.jwt.claims = '{"sub":"919e4714-9c68-42e2-af6f-000000000002","role":"authenticated"}';
select throws_ok(
    $$select submit_community('comment', 'Nexus TAP 451cb6 other account', null, 'Message', 'N3')$$,
    'PT429', null, 'A successful retry starts a new interval across accounts'
);

set local role anon;
set local request.jwt.claims = '{}';
set local request.headers = '{"cf-connecting-ip":"192.0.2.2"}';
select lives_ok(
    $$select submit_community('paper', 'Nexus TAP 451cb6 second', '10.99999/nexus-tap-451cb6', '', null)$$,
    'A different IP can submit the same pending DOI'
);
set local request.headers = '{"cf-connecting-ip":"192.0.2.3"}';
select lives_ok(
    $$select submit_community('correction', 'Nexus TAP 451cb6 correction', null, 'Explanation', 'N3-t3-10@1')$$,
    'A visitor can propose a correction'
);
set local request.headers = '{"cf-connecting-ip":"192.0.2.4"}';
select lives_ok(
    $$select submit_community('numerical', 'Nexus TAP 451cb6 numerical', null, 'Experiment', 'N3')$$,
    'A visitor can submit a numerical result'
);
set local request.headers = '{"cf-connecting-ip":"2001:db8::5"}';
select lives_ok(
    $$select submit_community('comment', 'Nexus TAP 451cb6 comment', '10.99999/nexus-tap-451cb6', 'Message', 'N3-t3-10@1')$$,
    'A visitor with an IPv6 address can comment on a result'
);
set local request.headers = '{"cf-connecting-ip":"2001:0db8:0:0:0:0:0:5"}';
select throws_ok(
    $$select submit_community('paper', 'Nexus TAP 451cb6 IPv6 retry', '10.99999/nexus-tap-451cb6', '', null)$$,
    'PT429', null, 'Equivalent IPv6 addresses share a cooldown'
);

reset role;
select is(
    (select count(*) from community_submissions
        where title like 'Nexus TAP 451cb6 %' and status = 'pending' and user_id is null),
    6::bigint, 'Every accepted draft starts pending without an account identifier'
);
update community_submissions set status = 'approved'
    where title in ('Nexus TAP 451cb6 paper', 'Nexus TAP 451cb6 comment') and doi = '10.99999/nexus-tap-451cb6';
select throws_ok(
    $$update community_submissions set status = 'approved'
        where title = 'Nexus TAP 451cb6 second' and doi = '10.99999/nexus-tap-451cb6'$$,
    '23505', null, 'Only one paper can be accepted per DOI'
);
update community_submissions set status = 'rejected'
    where title = 'Nexus TAP 451cb6 second' and doi = '10.99999/nexus-tap-451cb6';

set local role anon;
select is(
    (select count(id) from community_submissions where title like 'Nexus TAP 451cb6 %'),
    2::bigint, 'Visitors see only the approved paper and comment'
);
select is(
    (select notes from community_submissions where title = 'Nexus TAP 451cb6 paper'),
    'Test notes', 'Approval publishes the notes'
);
select is(
    (select target_id from community_submissions where kind = 'comment' and title = 'Nexus TAP 451cb6 comment'),
    'N3-t3-10@1', 'The public comment retains its target'
);
set local role authenticated;
set local request.jwt.claims = '{"sub":"919e4714-9c68-42e2-af6f-000000000001","role":"authenticated"}';
select is(
    (select count(id) from community_submissions where title like 'Nexus TAP 451cb6 %'),
    2::bigint, 'Signed-in readers see the same approved feed'
);

reset role;
update community_submissions set status = 'integrated', research_id = 'N8'
    where title = 'Nexus TAP 451cb6 paper' and doi = '10.99999/nexus-tap-451cb6';
set local role anon;
set local request.jwt.claims = '{}';
select is_empty(
    $$select id from community_submissions where title = 'Nexus TAP 451cb6 paper'$$,
    'An integrated paper leaves the public feed'
);

reset role;
select * from finish();
rollback;
