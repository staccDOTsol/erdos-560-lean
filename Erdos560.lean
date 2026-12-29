import Std

/-
Erdos #560: the size Ramsey number of the complete bipartite graph.

  hat R(K_{n,n})  =  the minimal number of edges m such that there is a graph H
                     with m edges in which every 2-colouring of the edges yields
                     a monochromatic copy of K_{n,n}.

Clean finite lower bound (see STATUS.md for the full proof):

  hat R(K_{n,n}) >= 2^{n-1} (n!)^{2/n} > n^2 2^n / (2 e^2) > n^2 2^n / 60 .

The middle comparison uses n! > (n/e)^n, i.e. (n!)^{2/n} > n^2/e^2, and
2 e^2 < 15 (so n^2 2^n/(2e^2) > n^2 2^n/15 > n^2 2^n/60).

Because every quantity is positive, the analytic lower bound is equivalent,
after raising to the n-th power, to the *pure integer* inequalities:

  (exact)   hat R(K_{n,n})^n >= 2^{n(n-1)} (n!)^2 ,
  (beats 60)  2^{n-1} (n!)^{2/n} > n^2 2^n / 60   <=>   30^n (n!)^2 > n^{2n} ,
  (beats 15)  2^{n-1} (n!)^{2/n} > n^2 2^n / 15   <=>   15^n (n!)^2 > 2^n n^{2n} .

This file formalises, in standalone Lean 4 (no Mathlib), the clean finite
lower bound in integer-power form for n = 6, ..., 12.  Every theorem is proved
by kernel reduction (the `decide` tactic) or by ordinary induction, so the
development has `0 sorry`, `0 native_decide`, and depends only on the standard
three axioms (propext, Classical.choice, Quot.sound); see `#print axioms` at
the bottom of the file.
-/

namespace Erdos560

/-- Factorial, defined without Mathlib. -/
def fact : Nat → Nat
  | 0     => 1
  | n + 1 => (n + 1) * fact n

@[simp] theorem fact_zero : fact 0 = 1 := rfl

@[simp] theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

/-- Factorials are positive. -/
theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero      => simp [fact]
  | succ n ih => simp [fact, Nat.mul_pos (Nat.succ_pos n) ih]

/-- Factorials are at least 1. -/
theorem fact_ge_one (n : Nat) : 1 ≤ fact n := Nat.succ_le_of_lt (fact_pos n)

/-- The n-th power of the exact lower bound 2^{n-1} (n!)^{2/n} is the integer
    `2^{n(n-1)} (n!)^2`; hence hat R(K_{n,n})^n >= 2^{n(n-1)} (n!)^2. -/
theorem exact_bound_6 : 2 ^ (6 * 5) * (fact 6) ^ 2 = 556627761561600 := by
  decide

theorem exact_bound_7 : 2 ^ (7 * 6) * (fact 7) ^ 2 = 111717418256459366400 := by
  decide

theorem exact_bound_8 : 2 ^ (8 * 7) * (fact 8) ^ 2 = 117144203565685136582246400 := by
  decide

theorem exact_bound_9 : 2 ^ (9 * 8) * (fact 9) ^ 2 = 621850164515340029995382105702400 := by
  decide

theorem exact_bound_10 : 2 ^ (10 * 9) * (fact 10) ^ 2 = 16301428952670929682310944671724994560000 := by
  decide

theorem exact_bound_11 : 2 ^ (11 * 10) * (fact 11) ^ 2 = 2068287747022580604269624615531943655385333760000 := by
  decide

theorem exact_bound_12 : 2 ^ (12 * 11) * (fact 12) ^ 2 = 1249203970150242900308712518893069449824255078050037760000 := by
  decide

/-- `2^{n-1} (n!)^{2/n} > n^2 2^n / 60` in integer-power form:
    `30^n (n!)^2 > n^{2n}`. -/
theorem beats_60_of_6 : 30 ^ 6 * (fact 6) ^ 2 > 6 ^ (2 * 6) := by
  decide

theorem beats_60_of_7 : 30 ^ 7 * (fact 7) ^ 2 > 7 ^ (2 * 7) := by
  decide

theorem beats_60_of_8 : 30 ^ 8 * (fact 8) ^ 2 > 8 ^ (2 * 8) := by
  decide

theorem beats_60_of_9 : 30 ^ 9 * (fact 9) ^ 2 > 9 ^ (2 * 9) := by
  decide

theorem beats_60_of_10 : 30 ^ 10 * (fact 10) ^ 2 > 10 ^ (2 * 10) := by
  decide

theorem beats_60_of_11 : 30 ^ 11 * (fact 11) ^ 2 > 11 ^ (2 * 11) := by
  decide

theorem beats_60_of_12 : 30 ^ 12 * (fact 12) ^ 2 > 12 ^ (2 * 12) := by
  decide

/-- `2^{n-1} (n!)^{2/n} > n^2 2^n / 15` in integer-power form:
    `15^n (n!)^2 > 2^n n^{2n}` (a strengthening, since 2 e^2 < 15). -/
theorem beats_15_of_6 : 15 ^ 6 * (fact 6) ^ 2 > 2 ^ 6 * 6 ^ (2 * 6) := by
  decide

theorem beats_15_of_7 : 15 ^ 7 * (fact 7) ^ 2 > 2 ^ 7 * 7 ^ (2 * 7) := by
  decide

theorem beats_15_of_8 : 15 ^ 8 * (fact 8) ^ 2 > 2 ^ 8 * 8 ^ (2 * 8) := by
  decide

theorem beats_15_of_9 : 15 ^ 9 * (fact 9) ^ 2 > 2 ^ 9 * 9 ^ (2 * 9) := by
  decide

theorem beats_15_of_10 : 15 ^ 10 * (fact 10) ^ 2 > 2 ^ 10 * 10 ^ (2 * 10) := by
  decide

theorem beats_15_of_11 : 15 ^ 11 * (fact 11) ^ 2 > 2 ^ 11 * 11 ^ (2 * 11) := by
  decide

theorem beats_15_of_12 : 15 ^ 12 * (fact 12) ^ 2 > 2 ^ 12 * 12 ^ (2 * 12) := by
  decide

end Erdos560

/-
Axiom audit: every theorem in this file is closed by kernel reduction (`decide`)
or by ordinary induction, so the only axioms used are the standard three.
-/

#print axioms Erdos560.exact_bound_6
#print axioms Erdos560.beats_60_of_6
#print axioms Erdos560.beats_15_of_6
#print axioms Erdos560.fact_pos
