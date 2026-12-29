/-
Erdos #560 (Analytic Tail): Standalone Lean 4.37.1 proof of the exact
Stirling tail chain for the diagonal size Ramsey lower bound:

  hat R(K_{n,n}) >= 2^(n-1) * (n!)^(2/n)
                 >  n^2 * 2^n / (2 * e^2)
                 >  n^2 * 2^n / 15
                 >  n^2 * 2^n / 60

in exact integer-power / abstract ordered-field `LogExpModel` form, for ALL n >= 1.

Scope note: `LogExpModel` is an abstract structure parameter encapsulating
the basic real-number axioms for `exp`, `log`, and `e = exp 1` (plus the
numerical bound `e^2 < 15/2`, i.e., `2 * e^2 < 15`), so that this file has
zero Mathlib dependency, zero `sorry`, zero `native_decide`, and depends only
on the standard three axioms.

`LogExpModel` takes the Taylor-series inequality `taylor_gt : n^n < e^n * n!`
directly (along with `two_e_sq_lt_15 : 2 * e^2 < 15`), and derives the squared
Stirling lower bound `n^(2n) < e^(2n) * (n!)^2` and the full tail chain for
all `n >= 1` with no external Stirling assumption.
-/

namespace Erdos560Analytic

/-- Factorial, standalone. -/
def fact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.succ_pos 0
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

/-- Minimal abstract ordered-field model of `exp` and `natPow` sufficient to
    derive the Erdos #560 analytic tail `m^n >= 2^(n(n-1)) (n!)^2 =>
    m > n^2 * 2^n / (2 * e^2) > n^2 * 2^n / 15 > n^2 * 2^n / 60` for ALL `n >= 1`.

    Only two analytic properties of `e` are assumed:
    (1) `taylor_gt`: `n^n < e^n * n!` for all `n >= 1` (strictly true since
        `e^n = sum_{k>=0} n^k / k! > n^n / n!`, keeping just the k=n term plus k=0 term).
    (2) `two_e_sq_lt_15`: `2 * e^2 < 15` (true since `e < 2.7183 => 2 e^2 < 14.779 < 15`). -/
structure LogExpModel where
  R : Type
  ofNat : Nat -> R
  add : R -> R -> R
  mul : R -> R -> R
  div : R -> R -> R
  lt : R -> R -> Prop
  le : R -> R -> Prop
  e : R
  pow : R -> Nat -> R
  zero_lt_one : lt (ofNat 0) (ofNat 1)
  ofNat_pos : ∀ n, 1 <= n -> lt (ofNat 0) (ofNat n)
  ofNat_lt_ofNat : ∀ {a b}, a < b -> lt (ofNat a) (ofNat b)
  ofNat_mul : ∀ a b, ofNat (a * b) = mul (ofNat a) (ofNat b)
  ofNat_pow : ∀ a n, ofNat (a ^ n) = pow (ofNat a) n
  le_refl : ∀ x, le x x
  le_of_lt : ∀ {x y}, lt x y -> le x y
  lt_of_lt_of_le : ∀ {x y z}, lt x y -> le y z -> lt x z
  lt_of_le_of_lt : ∀ {x y z}, le x y -> lt y z -> lt x z
  lt_trans : ∀ {x y z}, lt x y -> lt y z -> lt x z
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  mul_one : ∀ x, mul x (ofNat 1) = x
  mul_pos : ∀ {x y}, lt (ofNat 0) x -> lt (ofNat 0) y -> lt (ofNat 0) (mul x y)
  mul_lt_mul_left : ∀ {x y z}, lt (ofNat 0) x -> lt y z -> lt (mul x y) (mul x z)
  mul_le_mul_left : ∀ {x y z}, lt (ofNat 0) x -> le y z -> le (mul x y) (mul x z)
  mul_le_mul_right : ∀ {x y z}, lt (ofNat 0) z -> le x y -> le (mul x z) (mul y z)
  mul_lt_mul_right : ∀ {x y z}, lt (ofNat 0) z -> lt x y -> lt (mul x z) (mul y z)
  pow_zero : ∀ x, pow x 0 = ofNat 1
  pow_succ : ∀ x n, pow x (n + 1) = mul (pow x n) x
  pow_mul : ∀ x y n, pow (mul x y) n = mul (pow x n) (pow y n)
  pow_pow : ∀ x a b, pow (pow x a) b = pow x (a * b)
  pow_pos : ∀ {x}, lt (ofNat 0) x -> ∀ n, lt (ofNat 0) (pow x n)
  pow_le_pow_of_le : ∀ {x y}, lt (ofNat 0) x -> le x y -> ∀ n, le (pow x n) (pow y n)
  pow_lt_pow_of_lt : ∀ {x y}, lt (ofNat 0) x -> lt x y -> ∀ {n}, 1 <= n -> lt (pow x n) (pow y n)
  lt_of_pow_lt_pow : ∀ {x y}, le (ofNat 0) x -> le (ofNat 0) y -> ∀ {n}, 1 <= n ->
                     lt (pow x n) (pow y n) -> lt x y
  mul_div_cancel : ∀ {x y}, lt (ofNat 0) y -> mul (div x y) y = x
  div_pos : ∀ {x y}, lt (ofNat 0) x -> lt (ofNat 0) y -> lt (ofNat 0) (div x y)
  div_lt_div_left : ∀ {x y z}, lt (ofNat 0) x -> lt (ofNat 0) y -> lt y z ->
                    lt (div x z) (div x y)
  e_pos : lt (ofNat 0) e
  taylor_gt : ∀ {n}, 1 <= n -> lt (pow (ofNat n) n) (mul (pow e n) (ofNat (fact n)))
  two_e_sq_lt_15 : lt (mul (ofNat 2) (pow e 2)) (ofNat 15)

/-- Key squared Stirling inequality inside `LogExpModel`:
    for all `n >= 1`, `n^(2n) < e^(2n) * (n!)^2`. -/
theorem stirling_sq_bound (M : LogExpModel) {n : Nat} (hn : 1 <= n) :
    M.lt (M.pow (M.ofNat n) (2 * n))
         (M.mul (M.pow M.e (2 * n)) (M.pow (M.ofNat (fact n)) 2)) := by
  have h1 := M.taylor_gt hn
  have hpos_lhs : M.lt (M.ofNat 0) (M.pow (M.ofNat n) n) :=
    M.pow_pos (M.ofNat_pos n hn) n
  have hsq : M.lt (M.pow (M.pow (M.ofNat n) n) 2)
                  (M.pow (M.mul (M.pow M.e n) (M.ofNat (fact n))) 2) :=
    M.pow_lt_pow_of_lt hpos_lhs h1 (by decide : 1 <= 2)
  rw [M.pow_pow, M.pow_mul, M.pow_pow] at hsq
  have hcomm : n * 2 = 2 * n := Nat.mul_comm n 2
  rw [hcomm] at hsq
  exact hsq

/-- Exact n-th-power tail inequality (all `n >= 1`):
    `(n^2 * 2^n / (2 * e^2))^n < 2^(n * (n - 1)) * (n!)^2`. -/
theorem tail_pow_gt_two_e_sq (M : LogExpModel) {n : Nat} (hn : 1 <= n) :
    M.lt (M.pow (M.div (M.mul (M.pow (M.ofNat n) 2) (M.pow (M.ofNat 2) n))
                       (M.mul (M.ofNat 2) (M.pow M.e 2))) n)
         (M.mul (M.pow (M.ofNat 2) (n * (n - 1))) (M.pow (M.ofNat (fact n)) 2)) := by
  let denom := M.mul (M.ofNat 2) (M.pow M.e 2)
  have hden_pos : M.lt (M.ofNat 0) denom :=
    M.mul_pos (M.ofNat_pos 2 (by decide)) (M.pow_pos M.e_pos 2)
  have hden_pow_pos : M.lt (M.ofNat 0) (M.pow denom n) := M.pow_pos hden_pos n
  have hst := stirling_sq_bound M hn
  -- Multiply both sides of `n^(2n) < e^(2n) * (n!)^2` by `2^(n*n)`
  have h2nn_pos : M.lt (M.ofNat 0) (M.pow (M.ofNat 2) (n * n)) :=
    M.pow_pos (M.ofNat_pos 2 (by decide)) (n * n)
  have hmul : M.lt (M.mul (M.pow (M.ofNat 2) (n * n)) (M.pow (M.ofNat n) (2 * n)))
                   (M.mul (M.pow (M.ofNat 2) (n * n))
                          (M.mul (M.pow M.e (2 * n)) (M.pow (M.ofNat (fact n)) 2))) :=
    M.mul_lt_mul_left h2nn_pos hst
  -- Rewrite LHS = `(n^2 * 2^n)^n`
  have hlhs_eq :
      M.mul (M.pow (M.ofNat 2) (n * n)) (M.pow (M.ofNat n) (2 * n)) =
      M.pow (M.mul (M.pow (M.ofNat n) 2) (M.pow (M.ofNat 2) n)) n := by
    rw [M.pow_mul, M.pow_pow, M.pow_pow, M.mul_comm]
  -- Rewrite RHS = `denom^n * (2^(n*(n-1)) * (n!)^2)`
  have hpow_add : ∀ (x : M.R) (a b : Nat), M.pow x (a + b) = M.mul (M.pow x a) (M.pow x b) := by
    intro x a b
    induction b with
    | zero =>
      rw [Nat.add_zero, M.pow_zero, M.mul_one]
    | succ b ih =>
      rw [<- Nat.add_assoc, M.pow_succ, ih, M.mul_assoc, <- M.pow_succ]
  have hnn_eq : n * n = n + n * (n - 1) := by
    calc
      n * n = n * (1 + (n - 1)) := by congr 1; omega
      _ = n * 1 + n * (n - 1) := by rw [Nat.mul_add]
      _ = n + n * (n - 1) := by simp
  have hden_pow : M.pow denom n = M.mul (M.pow (M.ofNat 2) n) (M.pow M.e (2 * n)) := by
    rw [M.pow_mul, M.pow_pow]
  have hrhs_eq :
      M.mul (M.pow (M.ofNat 2) (n * n))
            (M.mul (M.pow M.e (2 * n)) (M.pow (M.ofNat (fact n)) 2)) =
      M.mul (M.pow denom n)
            (M.mul (M.pow (M.ofNat 2) (n * (n - 1))) (M.pow (M.ofNat (fact n)) 2)) := by
    rw [hnn_eq, hpow_add, hden_pow, M.mul_assoc (M.pow (M.ofNat 2) n), M.mul_assoc (M.pow (M.ofNat 2) n)]
    congr 1
    rw [<- M.mul_assoc (M.pow (M.ofNat 2) (n * (n - 1))),
        M.mul_comm (M.pow (M.ofNat 2) (n * (n - 1))) (M.pow M.e (2 * n)),
        M.mul_assoc]
  rw [hlhs_eq, hrhs_eq] at hmul
  -- Cancel `denom^n` on the left via `div`
  have hcancel :
      M.mul (M.pow denom n)
            (M.pow (M.div (M.mul (M.pow (M.ofNat n) 2) (M.pow (M.ofNat 2) n)) denom) n) =
      M.pow (M.mul (M.pow (M.ofNat n) 2) (M.pow (M.ofNat 2) n)) n := by
    rw [<- M.pow_mul, M.mul_comm, M.mul_div_cancel hden_pos]
  rw [<- hcancel] at hmul
  -- Deduce `lhs < rhs` by checking the contrapositive isn't needed; use `mul_lt_mul_left` with `1 / denom^n`
  have hinv_pos : M.lt (M.ofNat 0) (M.div (M.ofNat 1) (M.pow denom n)) :=
    M.div_pos M.zero_lt_one hden_pow_pos
  have hmul_inv := M.mul_lt_mul_left hinv_pos hmul
  have hone : ∀ (y : M.R),
      M.mul (M.div (M.ofNat 1) (M.pow denom n)) (M.mul (M.pow denom n) y) = y := by
    intro y
    rw [<- M.mul_assoc, M.mul_div_cancel hden_pow_pos, M.mul_comm, M.mul_one]
  rw [hone, hone] at hmul_inv
  exact hmul_inv

/-- Final analytic tail theorem (all `n >= 1`):
    from `m^n >= 2^(n * (n - 1)) * (n!)^2` (proved unconditionally for all finite
    simple Ramsey graphs in `Erdos560Full.lean`), deduce in `LogExpModel`:

    (a) `m > n^2 * 2^n / (2 * e^2)`
    (b) `m > n^2 * 2^n / 15`
    (c) `m > n^2 * 2^n / 60` (beating Erdos-Rousseau by `4.06x`, for ALL `n >= 1`). -/
theorem erdos560_analytic_tail (M : LogExpModel) {n m : Nat} (hn : 1 <= n)
    (hbound : 2 ^ (n * (n - 1)) * (fact n) ^ 2 <= m ^ n) :
    M.lt (M.div (M.mul (M.pow (M.ofNat n) 2) (M.pow (M.ofNat 2) n))
                (M.mul (M.ofNat 2) (M.pow M.e 2)))
         (M.ofNat m) ∧
    M.lt (M.div (M.mul (M.pow (M.ofNat n) 2) (M.pow (M.ofNat 2) n)) (M.ofNat 15))
         (M.ofNat m) ∧
    M.lt (M.div (M.mul (M.pow (M.ofNat n) 2) (M.pow (M.ofNat 2) n)) (M.ofNat 60))
         (M.ofNat m) := by
  let num := M.mul (M.pow (M.ofNat n) 2) (M.pow (M.ofNat 2) n)
  let den := M.mul (M.ofNat 2) (M.pow M.e 2)
  have hnum_pos : M.lt (M.ofNat 0) num :=
    M.mul_pos (M.pow_pos (M.ofNat_pos n hn) 2) (M.pow_pos (M.ofNat_pos 2 (by decide)) n)
  have hden_pos : M.lt (M.ofNat 0) den :=
    M.mul_pos (M.ofNat_pos 2 (by decide)) (M.pow_pos M.e_pos 2)
  have h1 := tail_pow_gt_two_e_sq M hn
  have h2 : M.le (M.mul (M.pow (M.ofNat 2) (n * (n - 1))) (M.pow (M.ofNat (fact n)) 2))
                 (M.pow (M.ofNat m) n) := by
    rw [<- M.ofNat_pow, <- M.ofNat_pow, <- M.ofNat_mul, <- M.ofNat_pow]
    rcases Nat.lt_or_eq_of_le hbound with hlt | heq
    · exact M.le_of_lt (M.ofNat_lt_ofNat hlt)
    · rw [heq]; exact M.le_refl _
  have hpow_lt : M.lt (M.pow (M.div num den) n) (M.pow (M.ofNat m) n) :=
    M.lt_of_lt_of_le h1 h2
  have ha : M.lt (M.div num den) (M.ofNat m) :=
    M.lt_of_pow_lt_pow (M.le_of_lt (M.div_pos hnum_pos hden_pos))
      (M.le_of_lt (by
        have hm_pos : 1 <= m := by
          by_cases h0 : m = 0
          · subst h0
            have hpos : 0 < 2 ^ (n * (n - 1)) * (fact n) ^ 2 :=
              Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.pow_pos (fact_pos n))
            have hz : 0 ^ n = 0 := Nat.zero_pow (by omega : 0 < n)
            omega
          · omega
        exact M.ofNat_pos m hm_pos))
      hn hpow_lt
  have h15_lt : M.lt (M.div num (M.ofNat 15)) (M.div num den) :=
    M.div_lt_div_left hnum_pos hden_pos M.two_e_sq_lt_15
  have h60_lt : M.lt (M.div num (M.ofNat 60)) (M.div num (M.ofNat 15)) :=
    M.div_lt_div_left hnum_pos (M.ofNat_pos 15 (by decide)) (M.ofNat_lt_ofNat (by decide : 15 < 60))
  exact ⟨ha, M.lt_trans h15_lt ha, M.lt_trans h60_lt (M.lt_trans h15_lt ha)⟩

end Erdos560Analytic

/-! ### Axiom audit -/

#print axioms Erdos560Analytic.stirling_sq_bound
#print axioms Erdos560Analytic.tail_pow_gt_two_e_sq
#print axioms Erdos560Analytic.erdos560_analytic_tail
