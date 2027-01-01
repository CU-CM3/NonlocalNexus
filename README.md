# Nonlocal Nexus

Explore nonlocal models through a [paper map](https://cu-cm3.github.io/NonlocalNexus/), [theorem matrix](https://cu-cm3.github.io/NonlocalNexus/#results?section=theory&view=matrix), [Lean proofs](https://cu-cm3.github.io/NonlocalNexus/?lean=) and [numerical experiments](https://cu-cm3.github.io/NonlocalNexus/#paper/N3/N3-figure-1%401?section=numerical).

## Architecture

```mermaid
flowchart TB
    accTitle: Where the reader gets its code and data
    accDescr: GitHub Actions deploys the reader from main. The reader loads a pinned catalog from research and exchanges community posts with Supabase.

    Dev([Web maintainer]) -->|Updates the site| Main["main branch<br/>Vue app and<br/>SQL migrations"]
    Curator([Research curator]) -->|Verifies and publishes| Research["research branch<br/>Papers, Lean proofs<br/>and numerical results"]
    Mod([Moderator]) -->|Reviews submissions| DB[("Supabase<br/>Posts and review status")]

    Main -->|GitHub Actions<br/>deploys dist/| Reader["GitHub Pages<br/>Reader in the browser"]
    Research -->|Manifest and<br/>pinned files| Reader
    DB <-->|Send submissions<br/>Read approved posts| Reader
    Reader <-->|Read and contribute| Visitor([Visitor])

    classDef person fill:#f7f8f9,stroke:#87939c,color:#272c30
    classDef branch fill:#eaf2f8,stroke:#446881,color:#1d4059
    classDef store fill:#fff5e5,stroke:#a57424,color:#694511
    classDef site fill:#285b49,stroke:#285b49,color:#fff
    class Dev,Curator,Mod,Visitor person
    class Main,Research branch
    class DB store
    class Reader site
```

The browser reads the [research manifest](https://github.com/CU-CM3/NonlocalNexus/blob/research/manifest.json) and checks the files from that commit against their published hashes.
[Content updates](https://github.com/CU-CM3/NonlocalNexus/tree/research#maintain-the-research-branch) need only `research`. Supabase stores no copy of the catalog.
Before running changed numerical code in the browser, review it and update the [trusted hash](src/replay-worker.js) on `main`.

## From submission to publication

Open **Find papers → Community contributions** to submit without an account.
Suggest content improvements or research directions. Write a high-level summary of a field or selected papers.
For a summary update, select the original, explain the change and propose a replacement.
On a result page, review the Lean statement or the numerical experiment against the paper.
Reviews apply to one snapshot and leave verification badges unchanged.
All contribution types share a limit of one successful submission per IP address every 60 seconds.

```mermaid
flowchart LR
    accTitle: From a guest submission to a catalog entry
    accDescr: Moderators publish approved submissions in the community feed. Curators can propose their inclusion in the research catalog. After publication, the moderator removes the post from the feed.

    subgraph Review["1 · Community review"]
        direction TB
        Submit([Visitor submits a post]) --> Pending["pending<br/>Private in Supabase"]
        Pending --> Check{"Moderator<br/>approves?"}
        Check -->|No| Rejected["rejected<br/>Stays private"]
        Check -->|Yes| Approved["approved<br/>Public in the feed"]
    end

    subgraph Publish["2 · Optional catalog update"]
        direction TB
        PR["Curator opens a PR<br/>against research"]
        PR -->|Review and export<br/>checks pass| Merge["Curator merges the PR"]
        Merge --> Release["GitHub Actions publishes<br/>the updated catalog"]
        Release -->|Moderator records<br/>the catalog ID| Integrated["integrated<br/>Leaves the feed"]
    end

    Review -.->|Selected<br/>approved posts| Publish

    classDef status fill:#fff5e5,stroke:#a57424,color:#694511
    classDef source fill:#eaf2f8,stroke:#446881,color:#1d4059
    classDef publicState fill:#285b49,stroke:#285b49,color:#fff
    classDef plain fill:#f7f8f9,stroke:#87939c,color:#272c30
    class Submit,Rejected plain
    class Pending,Check status
    class PR,Merge,Release source
    class Approved,Integrated publicState
    style Review fill:transparent,stroke:#87939c
    style Publish fill:transparent,stroke:#87939c
```

The feed shows only `approved` posts. For selected posts, the curator opens a pull request (PR) against `research` with supporting evidence.
After publication, the moderator checks the new catalog entry, records its `research_id` and sets the post to `integrated`.

[Moderation and database setup](supabase/README.md)

## Run and deploy

With Node.js 22.12 or later and a full clone of both branches, run `npm ci`, then `npm run dev`.
Open the [local reader](http://127.0.0.1:4175/NonlocalNexus/). Run `npm run build` to check the site files in `dist/`.

Publish both branches with their history. Set `main` as the default branch and select [GitHub Actions](.github/workflows/pages.yml) as the Pages source.
Each push to `main` builds the site and deploys `dist/` if the build succeeds.

[GPL v3](LICENSE) · [Third-party notices](public/THIRD_PARTY_NOTICES.txt)
