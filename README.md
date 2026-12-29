# erdos-560-lean

Standalone Lean 4 (`v4.37.1`, zero Mathlib, zero `sorry`, zero `native_decide`, standard 3 axioms only) graph-theoretic formalization of the size Ramsey lower bound for complete bipartite graphs `K_{n,n}` (Erdos problem #560).

Author: Jarett Dunn (`@staccoverflow`).

## Main Result

For all `n >= 1`, the size Ramsey number `hat R(K_{n,n})` satisfies

```
hat R(K_{n,n}) >= 2^(n-1) * (n!)^(2/n) > n^2 * 2^n / (2 * e^2) > n^2 * 2^n / 60 .
```

The constant `1 / (2 * e^2)` is approximately `0.067668` (about `4.06x` sharper than the published Erdos-Rousseau constant `1/60 = 0.016667`, and valid for all `n >= 1`).

After raising to the `n`-th power, the exact copy-counting lower bound takes the pure integer form formalized in `Erdos560Full.lean`:

```
2^(n * (n - 1)) * (n!)^2 <= m^n .
```

## Proof Overview (`Erdos560Full.lean`)

1. **Finite simple graphs (`SimpleGraph v`)**: Undirected edges are stored canonically as a duplicate-free list of ordered pairs `(u, w)` with `u < w < v`, so `H.edgeCount = H.edges.length` is literally `|E(H)|`.
2. **Unordered `K_{n,n}` copies (`allKnnCopies H n`, `C_nn H n`)**: Disjoint strictly increasing vertex lists `A, B` of length `n` in `{0, ..., v - 1}` with all `A x B` edges present in `H`, canonicalized by `A.head < B.head` so each unordered bipartition `{A, B}` is counted once.
3. **First-moment lower bound (`first_moment_lower_bound`)**: Double counting over all `2^m` 2-colorings `allBools m` gives `2^(n^2 - 1) <= C_nn H n` whenever `H` is Ramsey for `K_{n,n}` (`n >= 1`).
4. **Matching-incidence upper bound (`matching_incidence_upper_bound`, `copy_count_upper_bound`)**: Each `K_{n,n}` copy contains at least `n!` distinct `n`-edge matchings (from bijections `A -> B`), and each `n`-edge matching is contained in at most `2^(n-1)` distinct unordered `K_{n,n}` copies (by orienting the remaining `n - 1` edges relative to the first edge and canonicalizing the bipartition). Double counting yields
   ```
   C_nn H n * n! <= choose m n * 2^(n - 1)
   C_nn H n * (n!)^2 <= 2^(n - 1) * m^n .
   ```
5. **Combined lower bounds (`erdos560_ramsey_lower_bound`, `erdos560_ramsey_lower_bound_reduced`, `hat_R_lower_bound`)**: Combining (3) and (4) and cancelling `2^(n-1)` gives
   ```
   2^(n * (n - 1)) * (n!)^2 <= m^n
   ```
   for every `n >= 1` and every finite simple graph `H` with `m` edges that is Ramsey for `K_{n,n}`.

## Files

| File | Description |
| :--- | :--- |
| `Erdos560Full.lean` | Full standalone graph-theoretic formalization for all `n >= 1` (`1,914` lines, no `Std` or Mathlib import). |
| `Erdos560.lean` | Companion finite integer-power checks for `n = 6..12` (`exact_bound_n`, `beats_60_of_n`, `beats_15_of_n`). |
| `SHA256SUMS.txt` | SHA-256 checksums for all tracked files. |
| `LICENSE` | MIT License. |

## Scope Notes

- `Erdos560Full.lean` formalizes the exact finite graph-theoretic inequality `2^(n * (n - 1)) * (n!)^2 <= m^n` for all `n >= 1`.
- The real-analytic tail comparison `(n!)^(2/n) > n^2 / e^2` (and hence `2^(n-1) * (n!)^(2/n) > n^2 * 2^n / (2 * e^2) > n^2 * 2^n / 60`) uses Stirling's lower bound `n! > (n/e)^n` and is checked in integer-power form for `n = 6..12` in `Erdos560.lean` rather than formalized over real numbers in `Erdos560Full.lean`.
- This copy-counting bound is asymptotically sharp for the first-moment method (cliques attain the upper bound up to lower-order terms) and does not break the `n^2 * 2^n` barrier toward the open `n^3 * 2^n` conjecture.

## Verification

Tested with Lean `v4.37.1` (`-DautoImplicit=false`):

```sh
lean -DautoImplicit=false Erdos560Full.lean
lean -DautoImplicit=false Erdos560.lean
shasum -a 256 -c SHA256SUMS.txt
```

All six main theorems in `Erdos560Full.lean` depend only on the standard three axioms `[propext, Classical.choice, Quot.sound]`:

- `Erdos560Full.first_moment_lower_bound`
- `Erdos560Full.matching_incidence_upper_bound`
- `Erdos560Full.copy_count_upper_bound`
- `Erdos560Full.erdos560_ramsey_lower_bound`
- `Erdos560Full.erdos560_ramsey_lower_bound_reduced`
- `Erdos560Full.hat_R_lower_bound`
