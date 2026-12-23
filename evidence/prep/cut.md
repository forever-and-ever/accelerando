# Do the shifts have to feed the stores?

After the address crossover. Three new Graviton5 guests, no new rivals.
Keep its inputs, offsets, windows and rejection rules. Check the two
guard regions and the appropriate full output before and after timing.
Publish all rounds. Pool by guest, offset, mask and form.

Each row below uses masks 00, 55, c6, 7f and ff in that order. The
forty functions start with the same load of the first 32 input bytes
into Q4 and Q5. Arms 40 and 41 are the original 55, c6 bytes without
that load. All functions start at byte zero modulo 64.

| Arms | Form | Body |
|---|---|---|
| 0–4 | original | Unmodified |
| 5–9 | detached | Change only the stores' register fields to Q4 and Q5 |
| 10–14 | integer | Detached, replacing each shift in place with an integer add |
| 15–19 | stores | Detached without loop loads or shifts |
| 20–24 | fixed | Detached without loop loads; shift Q4 |
| 25–29 | before | Original plus one unused shift before each pair of shifts |
| 30–34 | add | Same with an integer add instead |
| 35–39 | after | Original plus one unused shift after each store site |

Arms 5–24 tile the output with the 32 bytes in Q4 and Q5. Those bytes
change on each transition. These controls do not compute the predictor.
They separate the store sequence from the presence and position of
vector work. Readiness, data and dependence all change on detaching.

Take two differences in user cycles per block: c6 minus 55, and 7f
minus ff. Call a gap present if ≥64 in all six cells, gone if within
±16 in all six, otherwise unresolved. Require the anchors and original
to reproduce the first gap before interpreting it. Prediction: present
in detached, gone in integer and stores. This would disfavor a pure
store limit and a necessary shift-to-store data dependence. The extra
work and fixed-input arms are diagnostic only; no attribution to an
undocumented hardware unit from timings alone.

ELF SHA-256:
`a8cf15d15d6360ea4e871e5639c2cf7bfc3a929856d0b4825d5b1a3befee9c49`.
