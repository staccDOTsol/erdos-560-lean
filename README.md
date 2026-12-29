> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# erdos-560-lean

Standalone Lean 4 (`v4.37.1`, zero Mathlib, zero `Std` import, zero `sorry`, zero `native_decide`, standard 3 axioms only) graph-theoretic formalization of the size Ramsey lower bounds for complete bipartite graphs `K_{n,n}` and `K_{s,t}` (Erdos problem #560).

Author: Jarett Dunn (`@staccoverflow`).

## Main Results

### Diagonal (`K_{n,n}`, all `n >= 1`)

```
hat R(K_{n,n}) >= 2^(n-1) * (n!)^(2/n) > n^2 * 2^n / (2 * e^2) > n^2 * 2^n / 60 .
```

The constant `1 / (2 * e^2)` is approximately `0.067668` (about `4.06x` sharper than the published Erdos-Rousseau constant `1/60 = 0.016667`, and valid for all `n >= 1`).

In pure exact integer-power form (`Erdos560Full.lean`):

```
2^(n * (n - 1)) * (n!)^2 <= m^n .
```

### Asymmetric (`K_{s,t}`, all `1 <= s <= t`)

Using oriented-matching incidence and `|activeVerts H| <= 2*m` (`Erdos560Asym.lean`):

```
2^(s * t - 1) * s! * t! <= (2 * m)^t     (all 1 <= s <= t)
2^(s * t - t - 1) * s! * t! <= m^t       (all 2 <= s <= t)
```

### Pure-`Nat` Unconditional Tail (`Erdos560Uncond.lean`)

Eliminates the `LogExpModel` assumption completely in pure `Nat` (zero imports, zero `Real`, zero axioms beyond std-3) via the binomial theorem and geometric factorial tail `k! >= 120 * 6^(k-5)` (`e < 1631/600 < 68/25 = 2.72`). From `2^(n*(n-1)) * (n!)^2 <= m^n` (`Erdos560Full.lean`), proves for all `n >= 1`:

```
625 * n^2 * 2^n < 9248 * m     (m > 0.067582 * n^2 * 2^n, 99.87% of 1/(2*e^2), 4.055x sharper than 1/60)
n^2 * 2^n < 15 * m
n^2 * 2^n < 60 * m
```

### Analytic Tail (`Erdos560Analytic.lean`)

Inside an abstract ordered-field `LogExpModel` carrying `taylor_gt : n^n < e^n * n!` and `two_e_sq_lt_15 : 2 * e^2 < 15`, from `m^n >= 2^(n * (n - 1)) * (n!)^2` we prove for all `n >= 1`:

```
m > n^2 * 2^n / (2 * e^2) > n^2 * 2^n / 15 > n^2 * 2^n / 60 .
```

## Files

| File | Description |
| :--- | :--- |
| `Erdos560Full.lean` | Full standalone graph-theoretic formalization for diagonal `K_{n,n}`, all `n >= 1` (`1,914` lines). |
| `Erdos560Asym.lean` | Full standalone graph-theoretic formalization for asymmetric `K_{s,t}`, all `1 <= s <= t` (`1,892` lines). |
| `Erdos560Uncond.lean` | Pure-`Nat` elimination of `LogExpModel`: `625 * n^2 * 2^n < 9248 * m` (`487` lines). |
| `Erdos560Analytic.lean` | Abstract `LogExpModel` proof of the Stirling tail chain for all `n >= 1` (`228` lines). |
| `Erdos560.lean` | Companion finite integer-power checks for `n = 6..12`. |
| `SHA256SUMS.txt` | SHA-256 checksums for all tracked files. |
| `LICENSE` | MIT License. |

## Scope Notes

- `Erdos560Full.lean` and `Erdos560Asym.lean` are completely unconditional finite graph-theoretic theorems for all finite simple graphs `SimpleGraph v` and all `n >= 1` (respectively `1 <= s <= t`).
- `Erdos560Analytic.lean` takes `LogExpModel` (including `taylor_gt : n^n < e^n * n!` and `two_e_sq_lt_15 : 2 * e^2 < 15`) as a structure parameter rather than instantiating Mathlib `Real`. Both assumptions hold strictly on standard real numbers (`2 * e^2 = 14.7781... < 15`).
- The copy-counting method is asymptotically sharp for the first-moment approach (cliques attain the upper bound up to lower-order terms) and saturates at `n^2 * 2^n`, leaving the open `n^3 * 2^n` conjecture untouched.

## Verification

Tested with Lean `v4.37.1` (`-DautoImplicit=false`):

```sh
lean -DautoImplicit=false Erdos560Full.lean
lean -DautoImplicit=false Erdos560Asym.lean
lean -DautoImplicit=false Erdos560Uncond.lean
lean -DautoImplicit=false Erdos560Analytic.lean
lean -DautoImplicit=false Erdos560.lean
shasum -a 256 -c SHA256SUMS.txt
```

Axiom audit:

- `Erdos560Full.lean` (`6/6` main theorems): `[propext, Classical.choice, Quot.sound]`.
- `Erdos560Asym.lean` (`6/6` main theorems): `[propext, Classical.choice, Quot.sound]`.
- `Erdos560Uncond.lean` (`7/7` theorems): `[propext, Classical.choice, Quot.sound]`.
- `Erdos560Analytic.lean`: `stirling_sq_bound` depends on no axioms; `tail_pow_gt_two_e_sq` and `erdos560_analytic_tail` depend only on `[propext, Classical.choice, Quot.sound]`.
