# Nonlocal Nexus

Explore nonlocal models through a [paper map](https://cu-cm3.github.io/NonlocalNexus/), [theorem matrix](https://cu-cm3.github.io/NonlocalNexus/#results?section=theory&view=matrix), [Lean proofs](https://cu-cm3.github.io/NonlocalNexus/?lean=) and [numerical experiments](https://cu-cm3.github.io/NonlocalNexus/#paper/N3/N3-figure-1%401?section=numerical).

## Architecture

```mermaid
flowchart TB
    Dev([Web maintainer]) -->|Updates the site| Main["main branch<br/>Vue app and migrations"]
    Curator([Research curator]) -->|Reviews evidence| Research["research branch<br/>Papers, Lean and numerics"]
    Moderator([Moderator]) -->|Reviews submissions| DB[("Supabase<br/>Submissions and status")]
    Main -->|GitHub Actions deploys| App["GitHub Pages reader"]
    Research -->|Manifest and verified files| App
    DB -->|Approved posts| App
    App -->|New submissions| DB
    Visitor([Visitor]) <-->|Browse and contribute| App
```

The browser reads the [research manifest](https://github.com/CU-CM3/NonlocalNexus/blob/research/manifest.json) and checks each file against the published hashes.
[Content updates](https://github.com/CU-CM3/NonlocalNexus/tree/research#maintain-the-research-branch) need only `research`. Supabase stores no copy of the catalog.
Before running changed numerical code in the browser, review it and update the [trusted hash](src/replay-worker.js) on `main`.

## From submission to publication

Open **Find papers → Community contributions** to submit without an account.
All contribution types share a limit of one successful submission per IP address every 60 seconds.

```mermaid
sequenceDiagram
    actor V as Visitor
    participant S as Supabase
    actor M as Moderator
    actor C as Curator
    participant R as research
    V->>S: Submit via the reader
    M->>S: Review pending item
    alt Decline
        M->>S: Set rejected
    else Publish in the feed
        M->>S: Set approved
        S-->>V: Show approved post
        opt Include in the catalog
            C->>S: Select approved post
            C->>R: Open PR with evidence
            R-->>C: Report test results
            C->>R: Merge after review<br/>and passing checks
            R-->>M: Verified snapshot published
            M->>S: Record research_id and set integrated
        end
    end
```

For selected posts, the curator opens a pull request against `research`.
After the merge, GitHub Actions publishes a verified snapshot. The moderator then marks the post as `integrated` to remove it from the feed.

[Moderation and database setup](supabase/README.md)

## Run and deploy

With Node.js 22.12 or later and a full clone of both branches, run `npm ci`, then `npm run dev`.
Open the [local reader](http://127.0.0.1:4175/NonlocalNexus/). Run `npm test` to build and check the site.

Publish both branches with their history. Set `main` as the default branch and select [GitHub Actions](.github/workflows/pages.yml) as the Pages source.
Each push to `main` runs the tests and deploys the site if they pass.

[GPL v3](LICENSE) · [Third-party notices](public/THIRD_PARTY_NOTICES.txt)
