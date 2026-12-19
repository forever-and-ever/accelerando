# Site

`site/build OUT` renders <https://accelerando.eternalist.moe> into `OUT`.
`site/deploy` commits a build of a clean, pushed `main` to the `gh-pages`
branch, which GitHub Pages serves. An ordinary push does not publish.

| File | Holds |
|---|---|
| `claims.toml` | One challenge per kernel: its contract and ABI, and for each target the receipt, proof, kernel source and launch files. The build derives every figure from them. |
| `prose.toml` | The byline, the landing sentence, the theory page and the terms of a bet. |
| `galley.css` | The stylesheet. |
| `dns.yaml` | The CNAME record, stack `eternalist-accelerando` in the eternalist.moe zone's account. |
