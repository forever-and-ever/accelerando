# Accelerando

`site/build OUT` renders <https://accelerando.eternalist.moe/>. The first two
lines of each HTML source supply the page title and description. Links
of the form `source:docs/library.md` resolve at the published commit.

`site/Prep.lean` checks the proposed AV1 stress case. It assumes a
limit on writes; it does not certify an implementation or a processor.
`./check` replays it. The widening plot uses the pooled cycle totals
in `site/data/stores.csv`, normalized to each guest’s reference.

To require an author's approval before an agent edits a passage, enclose it
in the following comments. They may also surround part of a line, the
title or the description.

```html
<!-- human -->
<p>Author’s copy.</p>
<!-- /human -->
```

[AGENTS.md](../AGENTS.md) sets the editing rule. The build rejects
unbalanced or nested markers and strips them from rendered HTML.
The comments are visible in the public source.

`site/deploy` publishes clean, pushed `main` to `gh-pages`. The
`eternalist-accelerando` stack owns the GitHub Pages CNAME in `dns.yaml`.

Only publish a time minimum with a replayable proof of correctness,
a joint schedule or stronger execution model, and a matching lower
bound across implementations. Keep ongoing work separate from results.
`./check` replays the earlier function receipts in
[functions.toml](../archive/functions.toml) independently of the site.

`draught/` contains the assets and font licenses from Draught
`496459a69b599e9ff889113476f04c26ef501b99`. Refresh from the pinned
Git tree (`git archive REV:assets`); the public build runs without a
local Draught checkout.
