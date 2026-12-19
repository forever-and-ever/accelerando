# Site

`site/build OUT` runs [the renderer](../tools/cards.py) to build <https://accelerando.eternalist.moe> into `OUT`.
`site/deploy` commits a build of a clean, pushed `main` to the `gh-pages`
branch, which GitHub Pages serves. An ordinary push does not publish. The site serves the exact function receipts beside their cards. A live speed challenge requires a separate measurement contract.

| File | Holds |
|---|---|
| `claims.toml` | Selects function receipts, model IDs, controls and any regional archives. The renderer checks the contract tables and recomputes archived medians and holdout errors. |
| `prose.toml` | Landing and theory pages. |
| `galley.css` | The stylesheet. |
| `dns.yaml` | The CNAME record, stack `eternalist-accelerando` in the eternalist.moe zone's account. |
