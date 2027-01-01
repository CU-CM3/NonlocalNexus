# Nonlocal Nexus

Explore nonlocal models through a [paper map](https://cu-cm3.github.io/NonlocalNexus/), [theorem matrix](https://cu-cm3.github.io/NonlocalNexus/#results?section=theory&view=matrix), [Lean proofs](https://cu-cm3.github.io/NonlocalNexus/?lean=) and [numerical experiments](https://cu-cm3.github.io/NonlocalNexus/#paper/N3/N3-figure-1%401?section=numerical).

## Architecture

<p align="center">
  <a href="docs/architecture.mmd" title="View Mermaid source">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="docs/architecture-dark.png">
      <img width="680" alt="GitHub Actions deploys the reader from main. The browser loads research files and exchanges community posts with Supabase." src="docs/architecture.png">
    </picture>
  </a>
</p>

The browser reads the [research manifest](https://github.com/CU-CM3/NonlocalNexus/blob/research/manifest.json) and checks the files from that commit against their published hashes.
[Content updates](https://github.com/CU-CM3/NonlocalNexus/tree/research#maintain-the-research-branch) need only `research`. Supabase stores no copy of the catalog.
Before running changed numerical code in the browser, review it and update the [trusted hash](src/replay-worker.js) on `main`.

## From submission to publication

Select **Contribute** to submit without an account.
Suggest content improvements or research directions. Write a high-level summary of a field or selected papers.
For a summary update, select the original, explain the change and propose a replacement.
Select **[Review](https://cu-cm3.github.io/NonlocalNexus/#reviews)** to find a result and compare its Lean statement or recorded experiment with the paper.
Reviews apply to one snapshot and leave verification badges unchanged.
All contribution types share a limit of one successful submission per IP address every 60 seconds.

<p align="center">
  <a href="docs/submission.mmd" title="View Mermaid source">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="docs/submission-dark.png">
      <img width="880" alt="A moderator approves or rejects a post. A curator can propose an approved post for the catalog through a separate pull request." src="docs/submission.png">
    </picture>
  </a>
</p>

The feed shows only `approved` posts. For selected posts, the curator opens a pull request (PR) against `research` with supporting evidence.
After publication, the moderator checks the new catalog entry, records its `research_id` and sets the post to `integrated`.

[Moderation and database setup](supabase/README.md)

## Run and deploy

With Node.js 22.12 or later and a full clone of both branches, run `npm ci`, then `npm run dev`.
Open the [local reader](http://127.0.0.1:4175/NonlocalNexus/). Run `npm run build` to check the site files in `dist/`.

Publish both branches with their history. Set `main` as the default branch and select [GitHub Actions](.github/workflows/pages.yml) as the Pages source.
Each push to `main` builds the site and deploys `dist/` if the build succeeds.

[GPL v3](LICENSE) · [Third-party notices](public/THIRD_PARTY_NOTICES.txt)
