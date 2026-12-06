# mathoverflow-313558

Lean 4 formalization proving the sharp distinguishing index bound
`D'(G) <= 1 + ceil(Delta^(1 / delta))` for every finite connected simple graph `G` with minimum
degree `delta >= 2` and maximum degree `Delta`, resolving MathOverflow question 313558, *Minimal
number of colours in distinguishing colouring of biconnected graphs*, posted by Lviv Scottish Book
(<https://mathoverflow.net/questions/313558>) from the problem posed on 7 April 2018 by Wilfried
Imrich, Rafal Kalinowski, and Monika Pilsniak in *The Lviv Scottish Book* (Vol. 1, p. 21), together
with the finite case of the connected `delta >= 2` conjecture of Pilsniak and Wozniak.

## Main Results

An edge-colouring `c` of a simple graph `G` is distinguishing if the identity is the only
automorphism of `G` preserving `c` on every edge of `G`. All proofs are self-contained in
`Mathoverflow313558.lean`:

- `exists_distinguishing_of_maxDegree_le_pow`: for every integer `m >= 2` and every finite
  connected simple graph `G` with `delta >= 2` and `Delta <= m^delta`, there exist a distinguishing
  `(m + 1)`-edge-colouring `c` and a vertex set `I` (`HasBlueTrunk G m c I`) whose complement is
  nonempty and independent and whose top-colour edges lie inside `I` and form a spanning tree of
  `I`, constructed from a depth-first search tree rooted at a non-cut vertex via recursive
  anchor-relative tree codes and a five-regime root and tree-center analysis.
- `connected_distinguishing_le_one_add_ceil_rpow` and `mathoverflow_313558`: every finite connected
  simple graph `G` with `delta >= 2`, and in particular every finite biconnected simple graph `G`,
  admits a distinguishing edge-colouring with `1 + ceil(Delta^(1 / delta))` colours.
- `exponential_gap_distinguishing_le_three`, `regular_distinguishing_le_three`, and
  `pendantFree_distinguishing_le_one_add_ceil_sqrt`: every finite connected simple graph `G` with
  `delta >= 2` and `Delta <= 2^delta` admits a distinguishing `3`-edge-colouring (recovering the
  `3`-colour bound for finite connected `d`-regular graphs with `d >= 2`), and every finite
  connected simple graph with `delta >= 2` admits a distinguishing edge-colouring with
  `1 + ceil(sqrt(Delta))` colours.
- `completeBipartite_sharp_window`: for all integers `d >= 2`, `m >= 2`, `k >= 0`, and `q` with
  `m^k < d` and `m^d - k <= q <= m^d`, the complete bipartite graph `K_{d, q}` is biconnected with
  minimum degree `d`, maximum degree `q`, and `1 + ceil(q^(1 / d)) = m + 1`, admits a
  distinguishing `(m + 1)`-edge-colouring, and admits no distinguishing `m`-edge-colouring
  (self-contained proof of the sharpness window following Fisher and Isaak, 2008, Imrich, Jerebic,
  and Klavzar, 2008, and Lehner, Pilsniak, and Stawiski, 2020).

The corresponding bound for infinite connected graphs of finite maximum degree, the full
classification of equality cases, and the `2`-colour conjecture for finite connected `d`-regular
graphs (`d >= 3`, `|V| >= 7`) remain open.

## Repository Layout

- `Mathoverflow313558.lean`: complete self-contained formalization and public theorems.
- `Challenge.lean` and `Solution.lean`: standalone statement specification and solution entry point
  verified by `comparator` via `comparator.json`.
- `paper/mathoverflow_313558.tex` and `paper/mathoverflow_313558.pdf`: mathematical exposition.
- `formalization.yaml`: metadata formatted for the Palomar registry
  (<https://submit.palomar-registry.org/>).

## Building and Verification

Requires Lean `v4.35.0-rc2` (specified in `lean-toolchain`) and Lake:

```sh
lake exe cache get
lake build
./scripts/verify-comparator.sh
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

All exported theorems depend only on the standard Lean axioms `propext`, `Classical.choice`, and
`Quot.sound`.

## License

Apache License 2.0 (see `LICENSE`).
