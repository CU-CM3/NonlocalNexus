# Community submissions

Guests can submit papers, theorems, numerical results, corrections, comments, reviews and proposals without an account.
`submit_community` accepts one submission per public IP every 60 seconds across all types.
HTTP 429 returns the remaining wait. Invalid drafts do not start the timer.

## Review

In the Supabase Table Editor, open `public.community_submissions`.
Check the DOI or target ID, supporting evidence and personal information.
Only `approved` rows appear in the public feed.

Lean fidelity and numerical reproduction reviews use the existing `comment` type.
The title records the review type, assessment and research commit. The versioned result ID goes in `target_id` and the reasoning in `notes`.
Before approval, check the cited edition, the pinned code and the comparison. A guest review carries no proof of identity.
The result page shows only reviews for its exact snapshot. Other releases remain visible in the feed.

Proposals also use `comment`. The `target_id` prefix identifies an `improvement`, `direction`, `summary` or `summary_update`.
Check the field, paper IDs or result ID. For updates, compare the replacement in `notes` with the cited research snapshot or approved post.
Approval publishes the proposal and leaves the original text in place.

| Status | Moderator action |
| --- | --- |
| `pending` | Review the submission. |
| `rejected` | Decline a duplicate or unsuitable suggestion. |
| `approved` | Publish in the feed. A curator can propose a [catalog change](../README.md#from-submission-to-publication). |
| `integrated` | After publication on `research`, set `research_id` to the published ID and remove the post from the feed. |

## Pause or reopen submissions

Run the appropriate statement in the SQL Editor, then refresh the panel.

```sql
-- Pause
revoke execute on function public.submit_community(text,text,text,text,text) from anon, authenticated;
```

```sql
-- Reopen
grant execute on function public.submit_community(text,text,text,text,text) to anon, authenticated;
```

## Setup

The hosted project already has the [migrations](migrations/). For a new project, apply them in order.
Expose only `public` to the Data API. Keep `nexus_private` and its keyed IP digests private.
Only the submission function can write guest posts. Keep direct inserts disabled.

Use [.env.example](../.env.example) for local settings. Set the same two public variables in GitHub Actions for forks.
Leave both blank to hide the panel. Never put a secret key in the client.

The hosted gateway sets [CF-Connecting-IP](https://supabase.com/docs/guides/api/query-plans).
For self-hosting, require a trusted proxy to overwrite it on every request and block direct upstream access.
Missing or invalid addresses return HTTP 503.
