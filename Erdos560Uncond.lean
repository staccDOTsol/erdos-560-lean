/-
Erdos Problem #560 (size Ramsey number of K_{n,n}):
Pure-Nat, zero-import Lean 4.37.1 elimination of the abstract `LogExpModel`
assumption in `Erdos560Analytic.lean`.

Proves unconditionally over `Nat`:
1. `fact_mul_choose_le_pow`: `k! * Nat.choose n k <= n ^ k` for all `n, k`.
2. `binomial_step_bound`: `25 * (n + 1) ^ n < 68 * n ^ n` for all `n >= 1`
   (since `sum_{k=0}^inf 1/k! < 2 + 1/2 + 1/6 + 1/24 + 1/100 = 1631/600 < 68/25 = 2.72`).
3. `pow_lt_e_approx_mul_fact`: `25 ^ n * n ^ n < 68 ^ n * n!` for all `n >= 1`.
4. `erdos560_uncond_9248`: From the graph-theoretic bound
   `2 ^ (n * (n - 1)) * (n!) ^ 2 <= m ^ n` (`Erdos560Full.lean`), for all `n >= 1`:
     `625 * n ^ 2 * 2 ^ n < 9248 * m`
   (i.e. `m > (625 / 9248) * n^2 * 2^n = 0.067582... * n^2 * 2^n`,
   over `99.87%` of `1 / (2 * e^2) = 0.067668...` and `4.055x` sharper than
   Erdos-Rousseau `1 / 60`).
5. `erdos560_uncond_15`: `n ^ 2 * 2 ^ n < 15 * m` for all `n >= 1`.
6. `erdos560_uncond_60`: `n ^ 2 * 2 ^ n < 60 * m` for all `n >= 1`.
-/

namespace Erdos560Uncond

/-- Elementary factorial. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Elementary binomial coefficient. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Elementary `sum_{k = 0}^{m - 1} f k`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumRange f m + f m

/-- Binomial theorem over `Nat`: `(a + b) ^ n = sum_{k = 0}^{n} binom n k * a ^ (n - k) * b ^ k`. -/
theorem binom_zero_of_lt {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [binom]
      rw [ih (by omega), ih (by omega)]

theorem add_pow_one_eq_sum (n : Nat) :
    (n + 1) ^ n = sumRange (fun k => binom n k * n ^ (n - k)) (n + 1) := by
  have hgen : ∀ m : Nat, (n + 1) ^ m = sumRange (fun k => binom m k * n ^ (m - k)) (m + 1) := by
    intro m
    induction m with
    | zero => simp [sumRange, binom]
    | succ m ih =>
      have hmul : (n + 1) ^ (m + 1) = (n + 1) ^ m * n + (n + 1) ^ m := by
        rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]
      rw [hmul, ih]
      have hsum_mul : ∀ t : Nat,
          sumRange (fun k => binom m k * n ^ (m - k)) t * n =
          sumRange (fun k => binom m k * n ^ (m + 1 - k)) t := by
        intro t
        induction t with
        | zero => simp [sumRange]
        | succ t iht =>
          simp only [sumRange, Nat.add_mul, iht]
          by_cases htm : t ≤ m
          · have hsub : m + 1 - t = (m - t) + 1 := by omega
            rw [hsub, Nat.pow_succ, Nat.mul_assoc]
          · have hz : binom m t = 0 := binom_zero_of_lt (by omega)
            simp [hz]
      rw [hsum_mul (m + 1)]
      have hmerge : ∀ t : Nat,
          sumRange (fun k => binom m k * n ^ (m + 1 - k)) (t + 1) +
          sumRange (fun k => binom m k * n ^ (m - k)) (t + 1) =
          sumRange (fun k => binom (m + 1) k * n ^ (m + 1 - k)) (t + 1) +
          binom m t * n ^ (m - t) := by
        intro t
        induction t with
        | zero =>
          simp [sumRange, binom]
        | succ t iht =>
          have hsub : m + 1 - (t + 1) = m - t := by omega
          have hterm : binom (m + 1) (t + 1) * n ^ (m + 1 - (t + 1)) =
              binom m t * n ^ (m - t) + binom m (t + 1) * n ^ (m - t) := by
            simp only [binom, hsub, Nat.add_mul]
          rw [show sumRange (fun k => binom m k * n ^ (m + 1 - k)) (t + 2) =
                sumRange (fun k => binom m k * n ^ (m + 1 - k)) (t + 1) +
                binom m (t + 1) * n ^ (m - t) by
              simp only [sumRange, hsub],
              show sumRange (fun k => binom m k * n ^ (m - k)) (t + 2) =
                sumRange (fun k => binom m k * n ^ (m - k)) (t + 1) +
                binom m (t + 1) * n ^ (m - (t + 1)) by
              rfl,
              show sumRange (fun k => binom (m + 1) k * n ^ (m + 1 - k)) (t + 2) =
                sumRange (fun k => binom (m + 1) k * n ^ (m + 1 - k)) (t + 1) +
                binom (m + 1) (t + 1) * n ^ (m + 1 - (t + 1)) by
              rfl,
              hterm]
          omega
      have hm := hmerge m
      have hlast : binom m m * n ^ (m - m) = binom (m + 1) (m + 1) * n ^ (m + 1 - (m + 1)) := by
        have hself : ∀ r : Nat, binom r r = 1 := by
          intro r
          induction r with
          | zero => rfl
          | succ r ihr => simp [binom, ihr, binom_zero_of_lt (by omega : r < r + 1)]
        simp [hself]
      simp only [sumRange]
      rw [← hlast]
      exact hm
  exact hgen n

/-- Falling-factorial bound: `fact k * binom n k <= n ^ k` for all `n, k`. -/
theorem fact_mul_binom_le_pow (n k : Nat) : fact k * binom n k ≤ n ^ k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [fact, binom]
    | succ k => simp [binom]
  | succ n ih =>
    cases k with
    | zero => simp [fact, binom]
    | succ k =>
      have hpascal : (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
        have haux : ∀ a b : Nat, (b + 1) * binom (a + 1) (b + 1) = (a + 1) * binom a b := by
          intro a
          induction a with
          | zero =>
            intro b
            cases b with
            | zero => simp [binom]
            | succ b => simp [binom]
          | succ a iha =>
            intro b
            cases b with
            | zero =>
              have h1 : ∀ r : Nat, binom r 1 = r := by
                intro r
                induction r with
                | zero => rfl
                | succ r ihr => simp [binom, ihr]; omega
              simp [binom, h1]; omega
            | succ b =>
              have h1 := iha b
              have h2 := iha (b + 1)
              have hadd : (b + 2) * (binom (a + 1) (b + 1) + binom (a + 1) (b + 2)) =
                  (b + 1) * binom (a + 1) (b + 1) + binom (a + 1) (b + 1) +
                  (b + 2) * binom (a + 1) (b + 2) := by
                rw [Nat.mul_add]
                congr 1
                rw [show b + 2 = (b + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
              change (b + 2) * (binom (a + 1) (b + 1) + binom (a + 1) (b + 2)) =
                  (a + 2) * binom (a + 1) (b + 1)
              rw [hadd, h1, h2]
              calc (a + 1) * binom a b + binom (a + 1) (b + 1) + (a + 1) * binom a (b + 1)
                  = (a + 1) * (binom a b + binom a (b + 1)) + binom (a + 1) (b + 1) := by
                      rw [Nat.mul_add]; omega
                _ = (a + 1) * binom (a + 1) (b + 1) + binom (a + 1) (b + 1) := rfl
                _ = (a + 2) * binom (a + 1) (b + 1) := by
                      rw [show a + 2 = (a + 1) + 1 by omega, Nat.add_mul (a + 1) 1, Nat.one_mul]
        exact haux n k
      have hL : fact (k + 1) * binom (n + 1) (k + 1) = (n + 1) * (fact k * binom n k) := by
        simp only [fact]
        calc (k + 1) * fact k * binom (n + 1) (k + 1)
            = fact k * (k + 1) * binom (n + 1) (k + 1) := by rw [Nat.mul_comm (k + 1) (fact k)]
          _ = fact k * ((k + 1) * binom (n + 1) (k + 1)) := Nat.mul_assoc _ _ _
          _ = fact k * ((n + 1) * binom n k) := by rw [hpascal]
          _ = (n + 1) * (fact k * binom n k) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (fact k) (n + 1), Nat.mul_assoc]
      have hpow : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (by omega) k
      have hmul : (n + 1) * (fact k * binom n k) ≤ (n + 1) * (n + 1) ^ k :=
        Nat.mul_le_mul_left (n + 1) (Nat.le_trans (ih k) hpow)
      rw [hL]
      calc (n + 1) * (fact k * binom n k)
          ≤ (n + 1) * (n + 1) ^ k := hmul
        _ = (n + 1) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Scaled term bound: `fact k * (binom n k * n ^ (n - k)) <= n ^ n` for `k <= n`. -/
private theorem term_mul_fact_le_pow (n k : Nat) (hk : k ≤ n) :
    fact k * (binom n k * n ^ (n - k)) ≤ n ^ n := by
  have h1 := fact_mul_binom_le_pow n k
  have h2 : (fact k * binom n k) * n ^ (n - k) ≤ n ^ k * n ^ (n - k) :=
    Nat.mul_le_mul_right _ h1
  rw [Nat.mul_assoc, ← Nat.pow_add, show k + (n - k) = n by omega] at h2
  exact h2

/-- Tail geometric bound for factorials: for `k >= 5`, `fact k >= 120 * 6 ^ (k - 5)`. -/
private theorem fact_ge_tail (k : Nat) (hk : 5 ≤ k) :
    120 * 6 ^ (k - 5) ≤ fact k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h5 : k < 5
    · have : k = 4 := by omega
      subst this
      simp [fact]
    · have hih := ih (by omega)
      have hsub : k + 1 - 5 = (k - 5) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      simp only [fact]
      calc 120 * (6 ^ (k - 5) * 6)
          = 6 * (120 * 6 ^ (k - 5)) := by
              rw [Nat.mul_comm (6 ^ (k - 5)) 6, ← Nat.mul_assoc, Nat.mul_comm 120 6,
                  Nat.mul_assoc]
        _ ≤ (k + 1) * fact k := Nat.mul_le_mul (by omega) hih

/-- Geometric tail sum bound: for every `m >= 0`,
`600 * sum_{j = 0}^{m - 1} (binom n (5 + j) * n ^ (n - (5 + j))) + 6 * (n ^ n / 6 ^ m)`
is bounded so that `600 * tail < 6 * n ^ n`.
We state the exact multiplication-free version using `6 ^ m`! -/
private theorem tail_sum_bound (n : Nat) :
    ∀ m : Nat, 5 + m ≤ n + 1 →
    600 * sumRange (fun k => binom n k * n ^ (n - k)) (5 + m) * 6 ^ m ≤
      600 * sumRange (fun k => binom n k * n ^ (n - k)) 5 * 6 ^ m +
      6 * n ^ n * (6 ^ m - 1) := by
  intro m hm
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hih := ih (by omega)
    have hk_le : 5 + m ≤ n := by omega
    have hterm_f := term_mul_fact_le_pow n (5 + m) hk_le
    have hfact_ge := fact_ge_tail (5 + m) (by omega)
    have hsub : 5 + m - 5 = m := by omega
    rw [hsub] at hfact_ge
    have hterm : 120 * 6 ^ m * (binom n (5 + m) * n ^ (n - (5 + m))) ≤ n ^ n :=
      Nat.le_trans (Nat.mul_le_mul_right _ hfact_ge) hterm_f
    have h600 : 600 * (binom n (5 + m) * n ^ (n - (5 + m))) * 6 ^ m ≤ 5 * n ^ n := by
      have heq : 600 * (binom n (5 + m) * n ^ (n - (5 + m))) * 6 ^ m =
          5 * (120 * 6 ^ m * (binom n (5 + m) * n ^ (n - (5 + m)))) := by
        calc 600 * (binom n (5 + m) * n ^ (n - (5 + m))) * 6 ^ m
            = (5 * 120) * (binom n (5 + m) * n ^ (n - (5 + m))) * 6 ^ m := rfl
          _ = 5 * (120 * ((binom n (5 + m) * n ^ (n - (5 + m))) * 6 ^ m)) := by
                rw [Nat.mul_assoc 5 120, Nat.mul_assoc 5, Nat.mul_assoc 120]
          _ = 5 * (120 * (6 ^ m * (binom n (5 + m) * n ^ (n - (5 + m))))) := by
                rw [Nat.mul_comm _ (6 ^ m)]
          _ = 5 * (120 * 6 ^ m * (binom n (5 + m) * n ^ (n - (5 + m)))) := by
                rw [← Nat.mul_assoc 120 (6 ^ m)]
      rw [heq]
      exact Nat.mul_le_mul_left 5 hterm
    have hsum_step : sumRange (fun k => binom n k * n ^ (n - k)) (5 + (m + 1)) =
        sumRange (fun k => binom n k * n ^ (n - k)) (5 + m) +
        binom n (5 + m) * n ^ (n - (5 + m)) := rfl
    rw [hsum_step, Nat.mul_add, Nat.add_mul, Nat.pow_succ]
    have h1 : 600 * sumRange (fun k => binom n k * n ^ (n - k)) (5 + m) * (6 ^ m * 6) ≤
        600 * sumRange (fun k => binom n k * n ^ (n - k)) 5 * (6 ^ m * 6) +
        6 * n ^ n * (6 ^ m - 1) * 6 := by
      have hm6 := Nat.mul_le_mul_right 6 hih
      rw [Nat.mul_assoc (600 * sumRange (fun k => binom n k * n ^ (n - k)) (5 + m)),
          Nat.add_mul,
          Nat.mul_assoc (600 * sumRange (fun k => binom n k * n ^ (n - k)) 5)] at hm6
      exact hm6
    have h2 : 600 * (binom n (5 + m) * n ^ (n - (5 + m))) * (6 ^ m * 6) ≤ 30 * n ^ n := by
      have hm6 := Nat.mul_le_mul_right 6 h600
      have hL : 600 * (binom n (5 + m) * n ^ (n - (5 + m))) * (6 ^ m * 6) =
          600 * (binom n (5 + m) * n ^ (n - (5 + m))) * 6 ^ m * 6 :=
        (Nat.mul_assoc _ _ 6).symm
      rw [hL]
      exact Nat.le_trans hm6 (by omega)
    have hpos6m : 1 ≤ 6 ^ m := Nat.one_le_pow m 6 (by decide)
    have hcomb : 6 * n ^ n * (6 ^ m - 1) * 6 + 30 * n ^ n = 6 * n ^ n * (6 ^ m * 6 - 1) := by
      have hsub1 : (6 ^ m - 1) * 6 + 5 = 6 ^ m * 6 - 1 := by omega
      calc 6 * n ^ n * (6 ^ m - 1) * 6 + 30 * n ^ n
          = 6 * n ^ n * ((6 ^ m - 1) * 6) + 6 * n ^ n * 5 := by
              rw [Nat.mul_assoc]
              have : 30 * n ^ n = 6 * n ^ n * 5 := by
                calc 30 * n ^ n = (6 * 5) * n ^ n := rfl
                  _ = 6 * (5 * n ^ n) := Nat.mul_assoc 6 5 _
                  _ = 6 * (n ^ n * 5) := by rw [Nat.mul_comm 5]
                  _ = 6 * n ^ n * 5 := (Nat.mul_assoc 6 _ 5).symm
              rw [this]
        _ = 6 * n ^ n * ((6 ^ m - 1) * 6 + 5) := (Nat.mul_add _ _ _).symm
        _ = 6 * n ^ n * (6 ^ m * 6 - 1) := by rw [hsub1]
    calc 600 * sumRange (fun k => binom n k * n ^ (n - k)) (5 + m) * (6 ^ m * 6) +
           600 * (binom n (5 + m) * n ^ (n - (5 + m))) * (6 ^ m * 6)
        ≤ 600 * sumRange (fun k => binom n k * n ^ (n - k)) 5 * (6 ^ m * 6) +
           6 * n ^ n * (6 ^ m - 1) * 6 + 30 * n ^ n := Nat.add_le_add h1 h2
      _ = 600 * sumRange (fun k => binom n k * n ^ (n - k)) 5 * (6 ^ m * 6) +
           6 * n ^ n * (6 ^ m * 6 - 1) := by rw [Nat.add_assoc, hcomb]

/-- Key rational upper bound on `(1 + 1/n)^n`:
For ALL `n >= 1`, `25 * (n + 1) ^ n < 68 * n ^ n` (since `e < 1631/600 < 68/25 = 2.72`). -/
theorem binomial_step_bound (n : Nat) (hn : 1 ≤ n) :
    25 * (n + 1) ^ n < 68 * n ^ n := by
  have hpow_pos : 0 < n ^ n := Nat.pow_pos (by omega)
  have hhead : 600 * sumRange (fun k => binom n k * n ^ (n - k)) 5 ≤ 1625 * n ^ n := by
    have h0 : 600 * (binom n 0 * n ^ (n - 0)) ≤ 600 * n ^ n := by
      simp [binom]
    have h1 : 600 * (binom n 1 * n ^ (n - 1)) ≤ 600 * n ^ n := by
      have htf := term_mul_fact_le_pow n 1 (by omega)
      have hf1 : fact 1 = 1 := rfl
      rw [hf1, Nat.one_mul] at htf
      exact Nat.mul_le_mul_left 600 htf
    have h2 : 600 * (binom n 2 * n ^ (n - 2)) ≤ 300 * n ^ n := by
      by_cases hn2 : 2 ≤ n
      · have := term_mul_fact_le_pow n 2 hn2
        have h300 := Nat.mul_le_mul_left 300 this
        have hf2 : fact 2 = 2 := rfl
        rw [hf2, ← Nat.mul_assoc] at h300
        exact h300
      · simp [binom_zero_of_lt (by omega : n < 2)]
    have h3 : 600 * (binom n 3 * n ^ (n - 3)) ≤ 100 * n ^ n := by
      by_cases hn3 : 3 ≤ n
      · have := term_mul_fact_le_pow n 3 hn3
        have h100 := Nat.mul_le_mul_left 100 this
        have hf3 : fact 3 = 6 := rfl
        rw [hf3, ← Nat.mul_assoc] at h100
        exact h100
      · simp [binom_zero_of_lt (by omega : n < 3)]
    have h4 : 600 * (binom n 4 * n ^ (n - 4)) ≤ 25 * n ^ n := by
      by_cases hn4 : 4 ≤ n
      · have := term_mul_fact_le_pow n 4 hn4
        have h25 := Nat.mul_le_mul_left 25 this
        have hf4 : fact 4 = 24 := rfl
        rw [hf4, ← Nat.mul_assoc] at h25
        exact h25
      · simp [binom_zero_of_lt (by omega : n < 4)]
    simp only [sumRange, Nat.mul_add]
    omega
  have h600_total : 600 * (n + 1) ^ n < 1632 * n ^ n := by
    rw [add_pow_one_eq_sum]
    by_cases hn4 : n + 1 ≤ 5
    · have hmono : sumRange (fun k => binom n k * n ^ (n - k)) (n + 1) ≤
          sumRange (fun k => binom n k * n ^ (n - k)) 5 := by
        have hstep : ∀ a b : Nat, a ≤ b →
            sumRange (fun k => binom n k * n ^ (n - k)) a ≤
            sumRange (fun k => binom n k * n ^ (n - k)) b := by
          intro a b hab
          induction hab with
          | refl => exact Nat.le_refl _
          | step _ ih => simp only [sumRange]; omega
        exact hstep (n + 1) 5 hn4
      have := Nat.mul_le_mul_left 600 hmono
      omega
    · let m := n + 1 - 5
      have hm_eq : 5 + m = n + 1 := by omega
      have htail := tail_sum_bound n m (by omega)
      rw [hm_eq] at htail
      have h6m_pos : 0 < 6 ^ m := Nat.pow_pos (by decide)
      have h6m_ge1 : 1 ≤ 6 ^ m := h6m_pos
      have hbound : 600 * sumRange (fun k => binom n k * n ^ (n - k)) (n + 1) * 6 ^ m <
          1632 * n ^ n * 6 ^ m := by
        have hhead_m : 600 * sumRange (fun k => binom n k * n ^ (n - k)) 5 * 6 ^ m ≤
            1625 * n ^ n * 6 ^ m := Nat.mul_le_mul_right (6 ^ m) hhead
        have htail_lt : 6 * n ^ n * (6 ^ m - 1) < 6 * n ^ n * 6 ^ m :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        have hsum_lt : 1625 * n ^ n * 6 ^ m + 6 * n ^ n * 6 ^ m = 1631 * n ^ n * 6 ^ m := by
          rw [← Nat.add_mul, ← Nat.add_mul]
        have hlt_1632 : 1631 * n ^ n * 6 ^ m < 1632 * n ^ n * 6 ^ m :=
          Nat.mul_lt_mul_of_pos_right (by omega) h6m_pos
        omega
      exact Nat.lt_of_mul_lt_mul_right hbound
  omega

/-- Pure-`Nat` exponential lower bound on factorial:
For ALL `n >= 1`, `25 ^ n * n ^ n < 68 ^ n * n!`. -/
theorem pow_lt_e_approx_mul_fact (n : Nat) (hn : 1 ≤ n) :
    25 ^ n * n ^ n < 68 ^ n * fact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp [fact]
    | succ k =>
      let n := k + 1
      have hih := ih (by omega : 1 ≤ n)
      have hstep := binomial_step_bound n (by omega : 1 ≤ n)
      calc 25 ^ (n + 1) * (n + 1) ^ (n + 1)
          = 25 ^ n * (n + 1) * (25 * (n + 1) ^ n) := by
              rw [Nat.pow_succ 25 n, Nat.pow_succ (n + 1) n]
              calc 25 ^ n * 25 * ((n + 1) ^ n * (n + 1))
                  = 25 ^ n * (25 * ((n + 1) ^ n * (n + 1))) := Nat.mul_assoc _ _ _
                _ = 25 ^ n * ((n + 1) * (25 * (n + 1) ^ n)) := by
                      rw [Nat.mul_comm ((n + 1) ^ n) (n + 1), ← Nat.mul_assoc 25 (n + 1),
                          Nat.mul_comm 25 (n + 1), Nat.mul_assoc (n + 1) 25]
                _ = 25 ^ n * (n + 1) * (25 * (n + 1) ^ n) := (Nat.mul_assoc _ _ _).symm
        _ < 25 ^ n * (n + 1) * (68 * n ^ n) :=
              Nat.mul_lt_mul_of_pos_left hstep (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))
        _ = 68 * (n + 1) * (25 ^ n * n ^ n) := by
              calc 25 ^ n * (n + 1) * (68 * n ^ n)
                  = 25 ^ n * ((n + 1) * (68 * n ^ n)) := Nat.mul_assoc _ _ _
                _ = 25 ^ n * (68 * ((n + 1) * n ^ n)) := by
                      rw [← Nat.mul_assoc (n + 1) 68, Nat.mul_comm (n + 1) 68, Nat.mul_assoc]
                _ = 68 * (25 ^ n * ((n + 1) * n ^ n)) := by
                      rw [← Nat.mul_assoc (25 ^ n) 68, Nat.mul_comm (25 ^ n) 68, Nat.mul_assoc]
                _ = 68 * ((n + 1) * (25 ^ n * n ^ n)) := by
                      rw [← Nat.mul_assoc (25 ^ n) (n + 1), Nat.mul_comm (25 ^ n) (n + 1),
                          Nat.mul_assoc]
                _ = 68 * (n + 1) * (25 ^ n * n ^ n) := (Nat.mul_assoc _ _ _).symm
        _ < 68 * (n + 1) * (68 ^ n * fact n) :=
              Nat.mul_lt_mul_of_pos_left hih (Nat.mul_pos (by decide) (by omega))
        _ = 68 ^ (n + 1) * fact (n + 1) := by
              simp only [fact]
              rw [Nat.pow_succ 68 n]
              calc 68 * (n + 1) * (68 ^ n * fact n)
                  = 68 * (68 ^ n * ((n + 1) * fact n)) := by
                      rw [Nat.mul_assoc 68, ← Nat.mul_assoc (n + 1) (68 ^ n),
                          Nat.mul_comm (n + 1) (68 ^ n), Nat.mul_assoc (68 ^ n)]
                _ = 68 ^ n * 68 * ((n + 1) * fact n) := by
                      rw [← Nat.mul_assoc 68 (68 ^ n), Nat.mul_comm 68 (68 ^ n)]

/-- **Main Unconditional Theorem (Erdos #560, pure-`Nat`, zero `LogExpModel`):**
From the graph-theoretic bound `2 ^ (n * (n - 1)) * (n!) ^ 2 <= m ^ n`
(proved unconditionally in `Erdos560Full.lean`), for ALL `n >= 1`:
  `625 * n ^ 2 * 2 ^ n < 9248 * m`
(i.e. `m > (625 / 9248) * n^2 * 2^n = 0.067582... * n^2 * 2^n`,
over `99.87%` of `1 / (2 * e^2) = 0.067668...`). -/
theorem erdos560_uncond_9248 {n m : Nat} (hn : 1 ≤ n)
    (hgraph : 2 ^ (n * (n - 1)) * fact n * fact n ≤ m ^ n) :
    625 * n ^ 2 * 2 ^ n < 9248 * m := by
  have he := pow_lt_e_approx_mul_fact n hn
  have he_sq : (25 ^ n * n ^ n) * (25 ^ n * n ^ n) < (68 ^ n * fact n) * (68 ^ n * fact n) :=
    Nat.mul_lt_mul_of_lt_of_lt he he
  have hL_pow : (25 ^ n * n ^ n) * (25 ^ n * n ^ n) = (625 * n ^ 2) ^ n := by
    have h625 : 625 = 25 * 25 := rfl
    rw [h625, Nat.mul_pow, Nat.mul_pow, Nat.pow_right_comm n 2 n, Nat.pow_two (n ^ n)]
    rw [Nat.mul_assoc, ← Nat.mul_assoc (n ^ n) (25 ^ n),
        Nat.mul_comm (n ^ n) (25 ^ n), Nat.mul_assoc (25 ^ n) (n ^ n),
        ← Nat.mul_assoc (25 ^ n) (25 ^ n)]
  have hR_pow : (68 ^ n * fact n) * (68 ^ n * fact n) = 4624 ^ n * (fact n * fact n) := by
    have h4624 : 4624 = 68 * 68 := rfl
    rw [h4624, Nat.mul_pow]
    rw [Nat.mul_assoc, ← Nat.mul_assoc (fact n) (68 ^ n),
        Nat.mul_comm (fact n) (68 ^ n), Nat.mul_assoc (68 ^ n) (fact n),
        ← Nat.mul_assoc (68 ^ n) (68 ^ n)]
  rw [hL_pow, hR_pow] at he_sq
  have hmul2 : (625 * n ^ 2 * 2 ^ n) ^ n < (9248 * m) ^ n := by
    have h2_pos : 0 < 2 ^ (n * (n - 1)) := Nat.pow_pos (by decide)
    have h1 : 2 ^ (n * (n - 1)) * (625 * n ^ 2) ^ n <
        2 ^ (n * (n - 1)) * (4624 ^ n * (fact n * fact n)) :=
      Nat.mul_lt_mul_of_pos_left he_sq h2_pos
    have hL : (625 * n ^ 2 * 2 ^ n) ^ n = 2 ^ n * (2 ^ (n * (n - 1)) * (625 * n ^ 2) ^ n) := by
      rw [Nat.mul_pow]
      have h2split : 2 ^ (n * n) = 2 ^ n * 2 ^ (n * (n - 1)) := by
        rw [← Nat.pow_add]
        congr 1
        have : n + n * (n - 1) = n * n := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          have : n ≤ n * n := Nat.le_mul_of_pos_left n (by omega)
          omega
        exact this.symm
      rw [← Nat.pow_mul, h2split, Nat.mul_comm ((625 * n ^ 2) ^ n) _, Nat.mul_assoc]
    have h9248 : 9248 = 2 * 4624 := rfl
    have hR : (9248 * m) ^ n = 2 ^ n * (4624 ^ n * m ^ n) := by
      rw [h9248, Nat.mul_pow, Nat.mul_pow, Nat.mul_assoc]
    rw [hL, hR]
    have hstep1 : 2 ^ n * (2 ^ (n * (n - 1)) * (625 * n ^ 2) ^ n) <
        2 ^ n * (2 ^ (n * (n - 1)) * (4624 ^ n * (fact n * fact n))) :=
      Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (by decide))
    have hstep2 : 2 ^ n * (2 ^ (n * (n - 1)) * (4624 ^ n * (fact n * fact n))) ≤
        2 ^ n * (4624 ^ n * m ^ n) := by
      apply Nat.mul_le_mul_left (2 ^ n)
      have hrearr : 2 ^ (n * (n - 1)) * (4624 ^ n * (fact n * fact n)) =
          4624 ^ n * (2 ^ (n * (n - 1)) * fact n * fact n) := by
        rw [← Nat.mul_assoc (2 ^ (n * (n - 1))) (4624 ^ n),
            Nat.mul_comm (2 ^ (n * (n - 1))) (4624 ^ n),
            Nat.mul_assoc (4624 ^ n), ← Nat.mul_assoc (2 ^ (n * (n - 1)))]
      rw [hrearr]
      exact Nat.mul_le_mul_left (4624 ^ n) hgraph
    exact Nat.lt_of_lt_of_le hstep1 hstep2
  exact (Nat.pow_lt_pow_iff_left (by omega : n ≠ 0)).mp hmul2

/-- Corollary: `n ^ 2 * 2 ^ n < 15 * m` for ALL `n >= 1` (`4.00x` sharper than `1/60`). -/
theorem erdos560_uncond_15 {n m : Nat} (hn : 1 ≤ n)
    (hgraph : 2 ^ (n * (n - 1)) * fact n * fact n ≤ m ^ n) :
    n ^ 2 * 2 ^ n < 15 * m := by
  have h := erdos560_uncond_9248 hn hgraph
  have hmul : 625 * (n ^ 2 * 2 ^ n) < 625 * (15 * m) := by
    rw [← Nat.mul_assoc 625 (n ^ 2) (2 ^ n)]
    omega
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Corollary: `n ^ 2 * 2 ^ n < 60 * m` for ALL `n >= 1` (matches Erdos-Rousseau statement). -/
theorem erdos560_uncond_60 {n m : Nat} (hn : 1 ≤ n)
    (hgraph : 2 ^ (n * (n - 1)) * fact n * fact n ≤ m ^ n) :
    n ^ 2 * 2 ^ n < 60 * m := by
  have h := erdos560_uncond_15 hn hgraph
  omega

end Erdos560Uncond
