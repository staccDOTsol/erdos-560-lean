/-
Erdos #560 (Asymmetric): Standalone Lean 4.37.1 formalization of the general
K_{s,t} copy-counting and size Ramsey lower bound (1 <= s <= t).

Main theorems (zero Mathlib, zero Std import, zero sorry, zero native_decide,
std-3 axioms only, compiled with -DautoImplicit=false):

  (1) First moment (all 1 <= s, 1 <= t):
      IsRamseyST H s t -> 2^(s*t - 1) <= C_st H s t

  (2) Oriented-matching copy count (all 1 <= s <= t):
      C_st H s t * descFact t s <= choose m s * 2^s * choose (2*m) (t - s)
      C_st H s t * fact s * fact t <= (2 * m)^t

  (3) Combined asymmetric size Ramsey lower bound (all 1 <= s <= t):
      IsRamseyST H s t -> 2^(s*t - 1) * fact s * fact t <= (2 * m)^t
      hat_R_st_lower_bound: (exists v H, H.edgeCount = m /\ IsRamseyST H s t) ->
                            2^(s*t - 1) * fact s * fact t <= (2 * m)^t

  (4) Reduced form for 2 <= s <= t:
      IsRamseyST H s t -> 2^(s*t - t - 1) * fact s * fact t <= m^t

Equivalent analytic form: hat R(K_{s,t}) >= 2^(s - 1 - 1/t) * (s! * t!)^(1/t).
-/

namespace Erdos560Asym

/-! ### Section 1: Elementary arithmetic -/

def fact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.succ_pos 0
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

def descFact : Nat -> Nat -> Nat
  | _, 0 => 1
  | m, n + 1 => m * descFact (m - 1) n

theorem descFact_eq_zero_of_lt {m k : Nat} (h : m < k) : descFact m k = 0 := by
  induction k generalizing m with
  | zero => exact absurd h (Nat.not_lt_zero m)
  | succ k ih =>
    cases m with
    | zero => simp [descFact]
    | succ m =>
      simp only [descFact, Nat.add_sub_cancel]
      rw [ih (Nat.lt_of_succ_lt_succ h)]
      simp

theorem descFact_succ_right (m k : Nat) :
    descFact m (k + 1) = (m - k) * descFact m k := by
  induction k generalizing m with
  | zero => simp [descFact]
  | succ k ih =>
    cases m with
    | zero => simp [descFact]
    | succ m =>
      have h1 : descFact m (k + 1) = (m - k) * descFact m k := ih m
      calc
        descFact (m + 1) (k + 1 + 1)
            = (m + 1) * descFact m (k + 1) := by simp [descFact]
        _ = (m + 1) * ((m - k) * descFact m k) := by rw [h1]
        _ = (m - k) * ((m + 1) * descFact m k) := Nat.mul_left_comm _ _ _
        _ = (m + 1 - (k + 1)) * descFact (m + 1) (k + 1) := by simp [descFact]

theorem descFact_mul_fact_eq_fact (t k : Nat) (h : k <= t) :
    descFact t k * fact (t - k) = fact t := by
  induction k with
  | zero => simp [descFact]
  | succ k ih =>
    have hkt : k <= t := Nat.le_of_succ_le h
    have hsub : t - k = (t - (k + 1)) + 1 := by omega
    rw [descFact_succ_right, Nat.mul_right_comm]
    have h2 : (t - k) * fact (t - (k + 1)) = fact (t - k) := by
      rw [hsub]
      simp [fact]
    calc
      (t - k) * fact (t - (k + 1)) * descFact t k
          = fact (t - k) * descFact t k := by rw [h2]
      _ = descFact t k * fact (t - k) := Nat.mul_comm _ _
      _ = fact t := ih hkt

def choose : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, k + 1 => choose m k + choose m (k + 1)

theorem choose_mono_left {m1 m2 : Nat} (k : Nat) (h : m1 <= m2) :
    choose m1 k <= choose m2 k := by
  induction h generalizing k with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    cases k with
    | zero => simp [choose]
    | succ k =>
      simp only [choose]
      exact Nat.le_trans (ih (k + 1)) (Nat.le_add_left _ _)

theorem choose_mul_fact_eq_descFact (m k : Nat) :
    choose m k * fact k = descFact m k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp [choose, fact, descFact]
    | succ k => simp [choose, fact, descFact]
  | succ m ih =>
    cases k with
    | zero => simp [choose, fact, descFact]
    | succ k =>
      have h1 : choose m k * fact k = descFact m k := ih k
      have h2 : choose m (k + 1) * fact (k + 1) = descFact m (k + 1) := ih (k + 1)
      have h3 : choose m k * fact (k + 1) = (k + 1) * descFact m k := by
        calc
          choose m k * fact (k + 1)
              = (k + 1) * (choose m k * fact k) := by simp [fact, Nat.mul_left_comm]
          _ = (k + 1) * descFact m k := by rw [h1]
      calc
        choose (m + 1) (k + 1) * fact (k + 1)
            = choose m k * fact (k + 1) + choose m (k + 1) * fact (k + 1) := by
              rw [choose, Nat.add_mul]
        _ = (k + 1) * descFact m k + descFact m (k + 1) := by rw [h3, h2]
        _ = (k + 1) * descFact m k + (m - k) * descFact m k := by rw [descFact_succ_right]
        _ = ((k + 1) + (m - k)) * descFact m k := by rw [<- Nat.add_mul]
        _ = (m + 1) * descFact m k := by
            by_cases hkm : k <= m
            · have hsum : (k + 1) + (m - k) = m + 1 := by omega
              rw [hsum]
            · have hlt : m < k := by omega
              rw [descFact_eq_zero_of_lt hlt]
              simp
        _ = descFact (m + 1) (k + 1) := by simp [descFact]

theorem descFact_le_pow (m n : Nat) : descFact m n <= m ^ n := by
  induction n generalizing m with
  | zero => simp [descFact]
  | succ n ih =>
    simp only [descFact, Nat.pow_succ]
    have h1 : descFact (m - 1) n <= (m - 1) ^ n := ih (m - 1)
    have h2 : (m - 1) ^ n <= m ^ n := Nat.pow_le_pow_left (Nat.sub_le m 1) n
    have h3 : descFact (m - 1) n <= m ^ n := Nat.le_trans h1 h2
    calc
      m * descFact (m - 1) n <= m * m ^ n := Nat.mul_le_mul_left m h3
      _ = m ^ n * m := Nat.mul_comm m (m ^ n)

theorem choose_mul_fact_le_pow (m k : Nat) : choose m k * fact k <= m ^ k := by
  rw [choose_mul_fact_eq_descFact]
  exact descFact_le_pow m k

/-! ### Section 2: Finite counting helpers on `List` -/

def sumList {a : Type} (l : List a) (f : a -> Nat) : Nat :=
  match l with
  | [] => 0
  | x :: xs => f x + sumList xs f

theorem sumList_zero {a : Type} (l : List a) : sumList l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [sumList, ih]

theorem sumList_const {a : Type} (l : List a) (c : Nat) :
    sumList l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumList]
  | cons _ xs ih => simp [sumList, ih, Nat.succ_mul, Nat.add_comm]

theorem sumList_mul_right {a : Type} (l : List a) (f : a -> Nat) (c : Nat) :
    sumList l (fun x => f x * c) = sumList l f * c := by
  induction l with
  | nil => simp [sumList]
  | cons _ _ ih => simp only [sumList, ih, Nat.add_mul]

theorem sumList_le_sumList {a : Type} (l : List a) {f g : a -> Nat}
    (h : ∀ x ∈ l, f x <= g x) : sumList l f <= sumList l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [sumList]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem mul_le_sumList {a : Type} (l : List a) (f : a -> Nat) (c : Nat)
    (h : ∀ x ∈ l, c <= f x) : l.length * c <= sumList l f := by
  rw [<- sumList_const l c]
  exact sumList_le_sumList l h

theorem sumList_swap {a b : Type} (xs : List a) (ys : List b) (r : a -> b -> Bool) :
    sumList xs (fun x => (ys.filter (fun y => r x y)).length) =
    sumList ys (fun y => (xs.filter (fun x => r x y)).length) := by
  induction xs with
  | nil =>
    simp only [sumList, List.filter_nil, List.length_nil]
    exact (sumList_zero ys).symm
  | cons x xs ih =>
    simp only [sumList, ih]
    have hstep : ∀ (l : List b),
        (l.filter (fun y => r x y)).length +
          sumList l (fun y => (xs.filter (fun x' => r x' y)).length) =
        sumList l (fun y => ((x :: xs).filter (fun x' => r x' y)).length) := by
      intro l
      induction l with
      | nil => simp [sumList]
      | cons y ys ihy =>
        have hlen_c : ∀ (p : a -> Bool), ((x :: xs).filter p).length =
            (if p x then 1 else 0) + (xs.filter p).length := by
          intro p
          rw [List.filter_cons]
          cases p x <;> simp [Nat.add_comm]
        rw [List.filter_cons, sumList, sumList, hlen_c (fun x' => r x' y)]
        cases hxy : r x y
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          rw [<- ihy]
          omega
        · simp only [↓reduceIte, List.length_cons]
          have := ihy
          omega
    exact hstep ys

theorem length_flatMap_eq_sumList {a b : Type} (l : List a) (f : a -> List b) :
    (l.flatMap f).length = sumList l (fun x => (f x).length) := by
  induction l with
  | nil => simp [sumList]
  | cons _ _ ih => simp [List.flatMap_cons, List.length_append, sumList, ih]

theorem length_le_of_nodup_subset {a : Type} [DecidableEq a] :
    ∀ (s t : List a), s.Nodup -> (∀ x ∈ s, x ∈ t) -> s.length <= t.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, t, hnd, hsub => by
    have hx := List.nodup_cons.mp hnd
    have hxt : x ∈ t := hsub x List.mem_cons_self
    have hsub' : ∀ y ∈ xs, y ∈ t.erase x := by
      intro y hy
      have hyt : y ∈ t := hsub y (List.mem_cons_of_mem x hy)
      have hyx : y ≠ x := fun h => hx.1 (h ▸ hy)
      exact (List.mem_erase_of_ne hyx).mpr hyt
    have ih := length_le_of_nodup_subset xs (t.erase x) hx.2 hsub'
    have hlen_erase : (t.erase x).length + 1 = t.length := by
      have := List.length_erase_of_mem hxt
      have hpos : 0 < t.length := List.length_pos_of_mem hxt
      omega
    simp only [List.length_cons]
    omega

theorem length_le_of_inj {a b : Type} [DecidableEq b] (l1 : List a) (l2 : List b) (f : a -> b)
    (hnd1 : l1.Nodup)
    (hmem : ∀ x ∈ l1, f x ∈ l2)
    (hinj : ∀ x ∈ l1, ∀ y ∈ l1, f x = f y -> x = y) :
    l1.length <= l2.length := by
  have hnd_map : (l1.map f).Nodup := by
    induction l1 with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.nodup_cons]
      have hx := List.nodup_cons.mp hnd1
      refine ⟨?_, ih hx.2 (fun y hy => hmem y (List.mem_cons_of_mem x hy))
        (fun y hy z hz h => hinj y (List.mem_cons_of_mem x hy) z (List.mem_cons_of_mem x hz) h)⟩
      intro hfx
      rw [List.mem_map] at hfx
      rcases hfx with ⟨y, hy, hfy⟩
      exact hx.1 (hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self hfy ▸ hy)
  have hsub : ∀ y ∈ l1.map f, y ∈ l2 := by
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    exact hmem x hx
  have hlen := length_le_of_nodup_subset (l1.map f) l2 hnd_map hsub
  simpa using hlen

theorem length_eq_of_nodup_iff {a : Type} [DecidableEq a] (s t : List a)
    (hnds : s.Nodup) (hndt : t.Nodup) (hiff : ∀ x, x ∈ s ↔ x ∈ t) :
    s.length = t.length :=
  Nat.le_antisymm
    (length_le_of_nodup_subset s t hnds (fun x hx => (hiff x).mp hx))
    (length_le_of_nodup_subset t s hndt (fun x hx => (hiff x).mpr hx))

theorem nodup_filter {a : Type} {l : List a} (p : a -> Bool) (hnd : l.Nodup) :
    (l.filter p).Nodup :=
  hnd.sublist List.filter_sublist

theorem nodup_flatMap {a b : Type} (l : List a) (f : a -> List b)
    (hnd : l.Nodup)
    (hndf : ∀ x ∈ l, (f x).Nodup)
    (hdisj : ∀ x ∈ l, ∀ y ∈ l, x ≠ y -> ∀ z, z ∈ f x -> z ∉ f y) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := List.nodup_cons.mp hnd
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨hndf x List.mem_cons_self,
            ih hx.2 (fun y hy => hndf y (List.mem_cons_of_mem x hy))
              (fun y hy z hz hyz => hdisj y (List.mem_cons_of_mem x hy) z (List.mem_cons_of_mem x hz) hyz),
            ?_⟩
    intro z hzx z' hzz' heq
    subst heq
    rw [List.mem_flatMap] at hzz'
    rcases hzz' with ⟨y, hy, hzy⟩
    have hxy : x ≠ y := fun h => hx.1 (h ▸ hy)
    exact hdisj x List.mem_cons_self y (List.mem_cons_of_mem x hy) hxy z hzx hzy

theorem nodup_map_of_inj {a b : Type} (l : List a) (f : a -> b)
    (hnd : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y -> x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hx.2 (fun y hy z hz h => hinj y (List.mem_cons_of_mem x hy) z (List.mem_cons_of_mem x hz) h)⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, hfy⟩
    exact hx.1 (hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self hfy ▸ hy)

/-! ### Section 3: `sublistsOfLen`, `perms`, `allBools`, `sortNat` -/

def sublistsOfLen {a : Type} : Nat -> List a -> List (List a)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs =>
    (sublistsOfLen k xs).map (x :: ·) ++ sublistsOfLen (k + 1) xs

theorem length_sublistsOfLen {a : Type} (k : Nat) (l : List a) :
    (sublistsOfLen k l).length = choose l.length k := by
  induction l generalizing k with
  | nil =>
    cases k <;> simp [sublistsOfLen, choose]
  | cons x xs ih =>
    cases k with
    | zero => simp [sublistsOfLen, choose]
    | succ k => simp [sublistsOfLen, choose, ih k, ih (k + 1)]

theorem mem_sublistsOfLen_length {a : Type} {k : Nat} {l s : List a}
    (h : s ∈ sublistsOfLen k l) : s.length = k := by
  induction l generalizing k s with
  | nil =>
    cases k with
    | zero => simp [sublistsOfLen] at h; subst h; rfl
    | succ k => simp [sublistsOfLen] at h
  | cons x xs ih =>
    cases k with
    | zero => simp [sublistsOfLen] at h; subst h; rfl
    | succ k =>
      simp [sublistsOfLen] at h
      rcases h with ⟨s', hs', rfl⟩ | hs
      · simp [ih hs']
      · exact ih hs

theorem mem_sublistsOfLen_sublist {a : Type} {k : Nat} {l s : List a}
    (h : s ∈ sublistsOfLen k l) : s.Sublist l := by
  induction l generalizing k s with
  | nil =>
    cases k with
    | zero => simp [sublistsOfLen] at h; subst h; exact List.Sublist.slnil
    | succ k => simp [sublistsOfLen] at h
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [sublistsOfLen, List.mem_cons, List.not_mem_nil, or_false] at h
      subst h
      exact List.nil_sublist _
    | succ k =>
      simp only [sublistsOfLen, List.mem_append, List.mem_map] at h
      rcases h with ⟨s', hs', rfl⟩ | hs
      · exact List.Sublist.cons_cons x (ih hs')
      · exact List.Sublist.cons x (ih hs)

theorem mem_sublistsOfLen_of_sublist {a : Type} :
    ∀ {s l : List a}, s.Sublist l -> s ∈ sublistsOfLen s.length l
  | _, _, List.Sublist.slnil => List.mem_cons_self
  | [], _ :: _, List.Sublist.cons _ _ => List.mem_cons_self
  | _ :: _, _ :: _, List.Sublist.cons _ hsub =>
    List.mem_append_right _ (mem_sublistsOfLen_of_sublist hsub)
  | _ :: _, _ :: _, List.Sublist.cons_cons _ hsub =>
    List.mem_append_left _ (List.mem_map_of_mem (mem_sublistsOfLen_of_sublist hsub))

theorem nodup_sublistsOfLen {a : Type} (k : Nat) (l : List a) (hnd : l.Nodup) :
    (sublistsOfLen k l).Nodup := by
  induction l generalizing k with
  | nil => cases k <;> simp [sublistsOfLen]
  | cons x xs ih =>
    cases k with
    | zero => simp [sublistsOfLen]
    | succ k =>
      have hx := List.nodup_cons.mp hnd
      simp only [sublistsOfLen, List.nodup_append]
      refine ⟨nodup_map_of_inj _ (x :: ·) (ih k hx.2) (fun _ _ _ _ h => by injection h),
              ih (k + 1) hx.2, ?_⟩
      intro s hs t ht heq
      rw [List.mem_map] at hs
      rcases hs with ⟨s', _, rfl⟩
      have hxt : x ∈ t := heq ▸ List.mem_cons_self
      exact hx.1 ((mem_sublistsOfLen_sublist ht).subset hxt)

def insertEverywhere {a : Type} (x : a) : List a -> List (List a)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertEverywhere x ys).map (y :: ·)

theorem length_insertEverywhere {a : Type} (x : a) (l : List a) :
    (insertEverywhere x l).length = l.length + 1 := by
  induction l with
  | nil => simp [insertEverywhere]
  | cons y ys ih => simp [insertEverywhere, ih]

theorem mem_insertEverywhere_mem_iff {a : Type} {x : a} {l p : List a}
    (hp : p ∈ insertEverywhere x l) : ∀ z, z ∈ p ↔ z = x ∨ z ∈ l := by
  induction l generalizing p with
  | nil => simp [insertEverywhere] at hp; subst hp; intro z; simp
  | cons y ys ih =>
    simp [insertEverywhere] at hp
    rcases hp with rfl | ⟨p', hp', rfl⟩
    · intro z; simp
    · intro z
      have hz := ih hp' z
      simp only [List.mem_cons, hz]
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

theorem mem_insertEverywhere_length {a : Type} {x : a} {l p : List a}
    (hp : p ∈ insertEverywhere x l) : p.length = l.length + 1 := by
  induction l generalizing p with
  | nil => simp [insertEverywhere] at hp; subst hp; rfl
  | cons y ys ih =>
    simp [insertEverywhere] at hp
    rcases hp with rfl | ⟨p', hp', rfl⟩
    · rfl
    · simp [ih hp']

theorem mem_insertEverywhere_nodup {a : Type} {x : a} {l p : List a}
    (hp : p ∈ insertEverywhere x l) (hxl : x ∉ l) (hnd : l.Nodup) : p.Nodup := by
  induction l generalizing p with
  | nil => simp [insertEverywhere] at hp; subst hp; simp
  | cons y ys ih =>
    simp [insertEverywhere] at hp
    have hy := List.nodup_cons.mp hnd
    have hxy : x ≠ y := fun h => hxl (h ▸ List.mem_cons_self)
    have hxys : x ∉ ys := fun h => hxl (List.mem_cons_of_mem y h)
    rcases hp with rfl | ⟨p', hp', rfl⟩
    · exact List.nodup_cons.mpr ⟨hxl, hnd⟩
    · refine List.nodup_cons.mpr ⟨?_, ih hp' hxys hy.2⟩
      intro hyp
      rcases (mem_insertEverywhere_mem_iff hp' y).mp hyp with rfl | hys
      · exact hxy rfl
      · exact hy.1 hys

theorem erase_of_mem_insertEverywhere {a : Type} [DecidableEq a] {x : a} :
    ∀ {l p : List a}, x ∉ l -> p ∈ insertEverywhere x l -> p.erase x = l
  | [], p, _, hp => by simp [insertEverywhere] at hp; subst hp; simp
  | y :: ys, p, hxl, hp => by
    have hxy : x ≠ y := fun h => hxl (h ▸ List.mem_cons_self)
    have hxys : x ∉ ys := fun h => hxl (List.mem_cons_of_mem y h)
    simp [insertEverywhere] at hp
    rcases hp with rfl | ⟨p', hp', rfl⟩
    · simp [List.erase_cons_head]
    · rw [List.erase_cons_tail (by intro h; exact hxy (beq_iff_eq.mp h).symm)]
      exact congrArg (y :: ·) (erase_of_mem_insertEverywhere hxys hp')

theorem nodup_insertEverywhere {a : Type} (x : a) (l : List a) (hxl : x ∉ l) :
    (insertEverywhere x l).Nodup := by
  induction l with
  | nil => simp [insertEverywhere]
  | cons y ys ih =>
    have hxy : x ≠ y := fun h => hxl (h ▸ List.mem_cons_self)
    have hxys : x ∉ ys := fun h => hxl (List.mem_cons_of_mem y h)
    simp only [insertEverywhere, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj _ (y :: ·) (ih hxys) (fun _ _ _ _ h => by injection h)⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨_, _, heq⟩
    injection heq with h
    exact hxy h.symm

def perms {a : Type} : List a -> List (List a)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertEverywhere x)

theorem mem_perms_props {a : Type} {l p : List a} (hnd : l.Nodup) (hp : p ∈ perms l) :
    p.length = l.length ∧ p.Nodup ∧ (∀ z, z ∈ p ↔ z ∈ l) := by
  induction l generalizing p with
  | nil => simp [perms] at hp; subst hp; simp
  | cons x xs ih =>
    have hx := List.nodup_cons.mp hnd
    simp [perms, List.mem_flatMap] at hp
    rcases hp with ⟨q, hq, hpq⟩
    have ⟨hlen, hndq, hmemq⟩ := ih hx.2 hq
    have hxq : x ∉ q := fun h => hx.1 ((hmemq x).mp h)
    refine ⟨?_, mem_insertEverywhere_nodup hpq hxq hndq, ?_⟩
    · rw [mem_insertEverywhere_length hpq, hlen]; rfl
    · intro z
      rw [mem_insertEverywhere_mem_iff hpq z, List.mem_cons, hmemq z]

theorem length_perms {a : Type} (l : List a) : (perms l).length = fact l.length := by
  have hlen_all : ∀ (xs : List a) (p : List a), p ∈ perms xs -> p.length = xs.length := by
    intro xs
    induction xs with
    | nil => intro p hp; simp [perms] at hp; subst hp; rfl
    | cons y ys ihy =>
      intro p hp
      simp [perms, List.mem_flatMap] at hp
      rcases hp with ⟨q, hq, hpq⟩
      rw [mem_insertEverywhere_length hpq, ihy q hq]; rfl
  induction l with
  | nil => simp [perms, fact]
  | cons x xs ih =>
    simp only [perms, List.length_cons, fact]
    have hsum : ∀ (ll : List (List a)), (∀ p ∈ ll, p.length = xs.length) ->
        (ll.flatMap (insertEverywhere x)).length = ll.length * (xs.length + 1) := by
      intro ll hlen
      induction ll with
      | nil => simp
      | cons p ps ihp =>
        simp [List.flatMap_cons, List.length_append, length_insertEverywhere,
              hlen p List.mem_cons_self,
              ihp (fun q hq => hlen q (List.mem_cons_of_mem p hq)),
              Nat.succ_mul, Nat.add_comm]
    rw [hsum (perms xs) (hlen_all xs), ih, Nat.mul_comm]

theorem nodup_perms {a : Type} [DecidableEq a] (l : List a) (hnd : l.Nodup) : (perms l).Nodup := by
  induction l with
  | nil => simp [perms]
  | cons x xs ih =>
    have hx := List.nodup_cons.mp hnd
    simp only [perms]
    refine nodup_flatMap (perms xs) (insertEverywhere x) (ih hx.2) ?_ ?_
    · intro p hp
      have hxp : x ∉ p := fun h => hx.1 (((mem_perms_props hx.2 hp).2.2 x).mp h)
      exact nodup_insertEverywhere x p hxp
    · intro p hp q hq hpq r hrp hrq
      have hxp : x ∉ p := fun h => hx.1 (((mem_perms_props hx.2 hp).2.2 x).mp h)
      have hxq : x ∉ q := fun h => hx.1 (((mem_perms_props hx.2 hq).2.2 x).mp h)
      exact hpq ((erase_of_mem_insertEverywhere hxp hrp).symm.trans (erase_of_mem_insertEverywhere hxq hrq))

/-- Ordered `s`-tuples of distinct elements from `l`. -/
def kPerms {a : Type} (s : Nat) (l : List a) : List (List a) :=
  (sublistsOfLen s l).flatMap perms

theorem length_kPerms {a : Type} (s : Nat) (l : List a) :
    (kPerms s l).length = descFact l.length s := by
  unfold kPerms
  rw [length_flatMap_eq_sumList]
  have hconst : ∀ u ∈ sublistsOfLen s l, (perms u).length = fact s := by
    intro u hu
    rw [length_perms, mem_sublistsOfLen_length hu]
  have hsum : sumList (sublistsOfLen s l) (fun u => (perms u).length) =
      (sublistsOfLen s l).length * fact s := by
    rw [<- sumList_const (sublistsOfLen s l) (fact s)]
    exact Nat.le_antisymm
      (sumList_le_sumList _ (fun u hu => Nat.le_of_eq (hconst u hu)))
      (sumList_le_sumList _ (fun u hu => Nat.le_of_eq (hconst u hu).symm))
  rw [hsum, length_sublistsOfLen, choose_mul_fact_eq_descFact]

theorem nodup_kPerms {a : Type} [DecidableEq a] (s : Nat) (l : List a) (hnd : l.Nodup) :
    (kPerms s l).Nodup := by
  unfold kPerms
  refine nodup_flatMap (sublistsOfLen s l) perms (nodup_sublistsOfLen s l hnd) ?_ ?_
  · intro u hu
    exact nodup_perms u (hnd.sublist (mem_sublistsOfLen_sublist hu))
  · intro u hu w hw hne q hqu hqw
    have hndu := hnd.sublist (mem_sublistsOfLen_sublist hu)
    have hndw := hnd.sublist (mem_sublistsOfLen_sublist hw)
    have hiff : ∀ z, z ∈ u ↔ z ∈ w := fun z =>
      ((mem_perms_props hndu hqu).2.2 z).symm.trans ((mem_perms_props hndw hqw).2.2 z)
    have hsub_eq : ∀ (x y z : List a), x.Sublist z -> y.Sublist z -> z.Nodup ->
        (∀ w, w ∈ x ↔ w ∈ y) -> x = y := by
      intro x y z hxz hyz hndz hxy
      induction z generalizing x y with
      | nil =>
        cases hxz; cases hyz; rfl
      | cons a zs ih =>
        have ha := List.nodup_cons.mp hndz
        cases hxz with
        | cons _ hx' =>
          cases hyz with
          | cons _ hy' => exact ih x y hx' hy' ha.2 hxy
          | cons_cons _ hy' =>
            have hax : a ∈ x := (hxy a).mpr List.mem_cons_self
            exact absurd (hx'.subset hax) ha.1
        | cons_cons _ hx' =>
          rename_i xs'
          cases hyz with
          | cons _ hy' =>
            have hay : a ∈ y := (hxy a).mp List.mem_cons_self
            exact absurd (hy'.subset hay) ha.1
          | cons_cons _ hy' =>
            rename_i ys'
            refine congrArg (a :: ·) (ih xs' ys' hx' hy' ha.2 ?_)
            intro w
            have hw := hxy w
            simp only [List.mem_cons] at hw
            constructor
            · intro hwx
              rcases hw.mp (Or.inr hwx) with rfl | hwy
              · exact absurd (hx'.subset hwx) ha.1
              · exact hwy
            · intro hwy
              rcases hw.mpr (Or.inr hwy) with rfl | hwx
              · exact absurd (hy'.subset hwy) ha.1
              · exact hwx
    exact hne (hsub_eq u w l (mem_sublistsOfLen_sublist hu) (mem_sublistsOfLen_sublist hw) hnd hiff)

theorem mem_kPerms_props {a : Type} {s : Nat} {l q : List a}
    (hnd : l.Nodup) (hq : q ∈ kPerms s l) :
    q.length = s ∧ q.Nodup ∧ (∀ z ∈ q, z ∈ l) := by
  unfold kPerms at hq
  simp only [List.mem_flatMap] at hq
  rcases hq with ⟨u, hu, hqu⟩
  have hsub := mem_sublistsOfLen_sublist hu
  have ⟨hlen, hndq, hmem⟩ := mem_perms_props (hnd.sublist hsub) hqu
  exact ⟨hlen.trans (mem_sublistsOfLen_length hu), hndq, fun z hz => hsub.subset ((hmem z).mp hz)⟩

def allBools : Nat -> List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBools n).map (true :: ·) ++ (allBools n).map (false :: ·)

theorem length_allBools (n : Nat) : (allBools n).length = 2 ^ n := by
  induction n with
  | zero => simp [allBools]
  | succ n ih => simp [allBools, ih, Nat.pow_succ, Nat.mul_succ]

theorem nodup_allBools (n : Nat) : (allBools n).Nodup := by
  induction n with
  | zero => simp [allBools]
  | succ n ih =>
    simp only [allBools, List.nodup_append]
    refine ⟨nodup_map_of_inj _ _ ih (fun _ _ _ _ h => by injection h),
            nodup_map_of_inj _ _ ih (fun _ _ _ _ h => by injection h), ?_⟩
    intro x hx y hy heq
    rw [List.mem_map] at hx hy
    rcases hx with ⟨_, _, rfl⟩
    rcases hy with ⟨_, _, rfl⟩
    injection heq with h
    cases h

theorem mem_allBools_iff {n : Nat} {bs : List Bool} :
    bs ∈ allBools n ↔ bs.length = n := by
  induction n generalizing bs with
  | zero => simp [allBools]
  | succ n ih =>
    cases bs with
    | nil => simp [allBools]
    | cons b rest =>
      simp only [allBools, List.mem_append, List.mem_map, List.length_cons, Nat.add_right_cancel_iff]
      cases b with
      | true =>
        constructor
        · rintro (⟨r, hr, heq⟩ | ⟨_, _, heq⟩)
          · injection heq with _ h; exact ih.mp (h ▸ hr)
          · injection heq with h; cases h
        · intro h; exact Or.inl ⟨rest, ih.mpr h, rfl⟩
      | false =>
        constructor
        · rintro (⟨_, _, heq⟩ | ⟨r, hr, heq⟩)
          · injection heq with h; cases h
          · injection heq with _ h; exact ih.mp (h ▸ hr)
        · intro h; exact Or.inr ⟨rest, ih.mpr h, rfl⟩

/-! ### Section 4: Strictly increasing `List Nat` and deduplicating `sortNat` -/

def StrictlyInc : List Nat -> Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ StrictlyInc (b :: rest)

theorem strictlyInc_head_lt {a : Nat} {xs : List Nat} (h : StrictlyInc (a :: xs)) :
    ∀ x ∈ xs, a < x := by
  induction xs generalizing a with
  | nil => intro _ hx; cases hx
  | cons b rest ih =>
    rcases h with ⟨hab, hrest⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact hab
    · exact Nat.lt_trans hab (ih hrest x hx')

theorem strictlyInc_nodup {l : List Nat} (h : StrictlyInc l) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b rest =>
      refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
      intro ha
      exact Nat.lt_irrefl a (strictlyInc_head_lt h a ha)

theorem strictlyInc_of_sublist :
    ∀ {s l : List Nat}, s.Sublist l -> StrictlyInc l -> StrictlyInc s
  | _, _, List.Sublist.slnil, _ => trivial
  | _, [_], List.Sublist.cons _ hsub, _ => strictlyInc_of_sublist hsub trivial
  | _, _ :: _ :: _, List.Sublist.cons _ hsub, h => strictlyInc_of_sublist hsub h.2
  | [_], _, List.Sublist.cons_cons _ _, _ => trivial
  | _ :: b :: _, _ :: _ :: _, List.Sublist.cons_cons _ hsub, h =>
    ⟨strictlyInc_head_lt h b (hsub.subset List.mem_cons_self),
     strictlyInc_of_sublist hsub h.2⟩

theorem strictlyInc_range (n : Nat) : StrictlyInc (List.range n) := by
  have haux : ∀ (start len : Nat), StrictlyInc (List.range' start len) := by
    intro start len
    induction len generalizing start with
    | zero => exact trivial
    | succ len ih =>
      cases len with
      | zero => exact trivial
      | succ len => exact ⟨Nat.lt_succ_self start, ih (start + 1)⟩
  rw [List.range_eq_range']
  exact haux 0 n

theorem eq_of_strictlyInc_mem_iff {s t : List Nat} (hs : StrictlyInc s) (ht : StrictlyInc t)
    (hiff : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons b _ => exact absurd ((hiff b).mpr List.mem_cons_self) (List.not_mem_nil)
  | cons a as ih =>
    cases t with
    | nil => exact absurd ((hiff a).mp List.mem_cons_self) (List.not_mem_nil)
    | cons b bs =>
      have ha_in : a ∈ b :: bs := (hiff a).mp List.mem_cons_self
      have hb_in : b ∈ a :: as := (hiff b).mpr List.mem_cons_self
      have hab : a = b := by
        simp only [List.mem_cons] at ha_in hb_in
        rcases ha_in with rfl | ha_bs
        · rfl
        · rcases hb_in with rfl | hb_as
          · rfl
          · have h1 : b < a := strictlyInc_head_lt ht a ha_bs
            have h2 : a < b := strictlyInc_head_lt hs b hb_as
            omega
      subst hab
      have hs' : StrictlyInc as := by cases as with | nil => exact trivial | cons _ _ => exact hs.2
      have ht' : StrictlyInc bs := by cases bs with | nil => exact trivial | cons _ _ => exact ht.2
      have hiff' : ∀ x, x ∈ as ↔ x ∈ bs := by
        intro x
        have hx := hiff x
        simp only [List.mem_cons] at hx
        constructor
        · intro hxa
          rcases hx.mp (Or.inr hxa) with rfl | hxb
          · exact absurd (strictlyInc_head_lt hs x hxa) (Nat.lt_irrefl x)
          · exact hxb
        · intro hxb
          rcases hx.mpr (Or.inr hxb) with rfl | hxa
          · exact absurd (strictlyInc_head_lt ht x hxb) (Nat.lt_irrefl x)
          · exact hxa
      exact congrArg (a :: ·) (ih hs' ht' hiff')

def insertNat (x : Nat) : List Nat -> List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x == y then y :: ys else y :: insertNat x ys

theorem mem_insertNat_iff (x z : Nat) (l : List Nat) :
    z ∈ insertNat x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertNat]
  | cons y ys ih =>
    simp only [insertNat]
    split
    · simp
    · split
      · rename_i hxy
        have : x = y := by simpa using hxy
        subst this
        simp only [List.mem_cons]
        constructor
        · rintro (rfl | h)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | h)
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr h
      · simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)

theorem length_insertNat_le (x : Nat) (l : List Nat) :
    (insertNat x l).length <= l.length + 1 := by
  induction l with
  | nil => simp [insertNat]
  | cons y ys ih =>
    simp only [insertNat]
    split
    · simp
    · split
      · simp
      · simp only [List.length_cons]; omega

theorem strictlyInc_insertNat (x : Nat) {l : List Nat} (h : StrictlyInc l) :
    StrictlyInc (insertNat x l) := by
  induction l with
  | nil => exact trivial
  | cons y ys ih =>
    simp only [insertNat]
    split
    · rename_i hlt; exact ⟨hlt, h⟩
    · split
      · exact h
      · rename_i hnotlt hnoteq
        have hyx : y < x := by
          have hne : x ≠ y := by intro heq; subst heq; simp at hnoteq
          omega
        have hys : StrictlyInc ys := by cases ys with | nil => exact trivial | cons _ _ => exact h.2
        have hres : StrictlyInc (insertNat x ys) := ih hys
        cases hlist : insertNat x ys with
        | nil => exact trivial
        | cons z zs =>
          refine ⟨?_, hlist ▸ hres⟩
          have hz_in : z ∈ insertNat x ys := hlist ▸ List.mem_cons_self
          rcases (mem_insertNat_iff x z ys).mp hz_in with rfl | hzys
          · exact hyx
          · exact strictlyInc_head_lt h z hzys

def sortNat : List Nat -> List Nat
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

theorem mem_sortNat_iff (z : Nat) (l : List Nat) : z ∈ sortNat l ↔ z ∈ l := by
  induction l with
  | nil => simp [sortNat]
  | cons x xs ih => simp only [sortNat, mem_insertNat_iff, ih, List.mem_cons]

theorem strictlyInc_sortNat (l : List Nat) : StrictlyInc (sortNat l) := by
  induction l with
  | nil => exact trivial
  | cons x xs ih => exact strictlyInc_insertNat x ih

theorem length_sortNat_le (l : List Nat) : (sortNat l).length <= l.length := by
  induction l with
  | nil => simp [sortNat]
  | cons x xs ih =>
    have h1 := length_insertNat_le x (sortNat xs)
    simp only [sortNat, List.length_cons]
    omega

/-! ### Section 5: Finite simple graphs, `K_{s,t}` copies, and Ramsey property -/

abbrev Edge := Nat × Nat

def mkEdge (a b : Nat) : Edge := if a < b then (a, b) else (b, a)

theorem mkEdge_symm (a b : Nat) : mkEdge a b = mkEdge b a := by
  unfold mkEdge
  by_cases h1 : a < b
  · have h2 : ¬ b < a := by omega
    simp [h1, h2]
  · by_cases h2 : b < a
    · simp [h1, h2]
    · have : a = b := by omega
      subst this; simp

theorem mkEdge_eq_of_lt {a b : Nat} (h : a < b) : mkEdge a b = (a, b) := by
  simp [mkEdge, h]

theorem mkEdge_eq_iff {a b c d : Nat} :
    mkEdge a b = mkEdge c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold mkEdge
  by_cases h1 : a < b <;> by_cases h2 : c < d <;> simp only [h1, h2, ↓reduceIte]
  · constructor
    · intro h; cases h; exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · omega
  · constructor
    · intro h; cases h; exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · omega
      · rfl
  · constructor
    · intro h; cases h; exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · omega
      · rfl
  · constructor
    · intro h; cases h; exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · have : a = b := by omega
        subst this; rfl

/-- Finite simple graph on vertex set `{0, ..., v - 1}` with canonical undirected edges. -/
structure SimpleGraph (v : Nat) where
  edges : List Edge
  nodup : edges.Nodup
  valid : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < v

def SimpleGraph.edgeCount {v : Nat} (H : SimpleGraph v) : Nat := H.edges.length

def SimpleGraph.adj {v : Nat} (H : SimpleGraph v) (a b : Nat) : Prop :=
  mkEdge a b ∈ H.edges

def SimpleGraph.adjB {v : Nat} (H : SimpleGraph v) (a b : Nat) : Bool :=
  decide (mkEdge a b ∈ H.edges)

def edgeListVerts : List Edge -> List Nat
  | [] => []
  | e :: es => e.1 :: e.2 :: edgeListVerts es

theorem length_edgeListVerts (es : List Edge) : (edgeListVerts es).length = 2 * es.length := by
  induction es with
  | nil => simp [edgeListVerts]
  | cons _ _ ih => simp [edgeListVerts, ih]; omega

theorem mem_edgeListVerts_iff (es : List Edge) (x : Nat) :
    x ∈ edgeListVerts es ↔ ∃ e ∈ es, x = e.1 ∨ x = e.2 := by
  induction es with
  | nil => simp [edgeListVerts]
  | cons e es ih =>
    simp only [edgeListVerts, List.mem_cons, ih]
    constructor
    · rintro (rfl | rfl | ⟨e', he', hx⟩)
      · exact ⟨e, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨e, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨e', Or.inr he', hx⟩
    · rintro ⟨e', (rfl | he'), hx⟩
      · rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨e', he', hx⟩)

/-- Sorted deduplicated list of all non-isolated vertices of `H`. -/
def activeVerts {v : Nat} (H : SimpleGraph v) : List Nat :=
  sortNat (edgeListVerts H.edges)

theorem activeVerts_length_le {v : Nat} (H : SimpleGraph v) :
    (activeVerts H).length <= 2 * H.edgeCount :=
  Nat.le_trans (length_sortNat_le _) (Nat.le_of_eq (length_edgeListVerts H.edges))

theorem mem_activeVerts_of_adj {v : Nat} (H : SimpleGraph v) {a b : Nat}
    (h : H.adj a b) : b ∈ activeVerts H := by
  rw [activeVerts, mem_sortNat_iff, mem_edgeListVerts_iff]
  refine ⟨mkEdge a b, h, ?_⟩
  unfold mkEdge
  split <;> simp

/-- Ordered copies `(A, B)` of `K_{s,t}` in `H`: disjoint strictly increasing lists
    with `|A| = s`, `|B| = t`, and all `A x B` edges in `H`. -/
def isKstCopyB {v : Nat} (H : SimpleGraph v) (A B : List Nat) : Bool :=
  A.all (fun a => decide (a ∉ B)) &&
  A.all (fun a => B.all (fun b => H.adjB a b))

def allKstCopies {v : Nat} (H : SimpleGraph v) (s t : Nat) : List (List Nat × List Nat) :=
  let setsA := sublistsOfLen s (List.range v)
  let setsB := sublistsOfLen t (List.range v)
  (setsA.flatMap (fun A => setsB.map (fun B => (A, B)))).filter (fun p => isKstCopyB H p.1 p.2)

def C_st {v : Nat} (H : SimpleGraph v) (s t : Nat) : Nat :=
  (allKstCopies H s t).length

theorem nodup_allKstCopies {v : Nat} (H : SimpleGraph v) (s t : Nat) :
    (allKstCopies H s t).Nodup := by
  unfold allKstCopies
  apply nodup_filter
  have hA := nodup_sublistsOfLen s (List.range v) (strictlyInc_nodup (strictlyInc_range v))
  have hB := nodup_sublistsOfLen t (List.range v) (strictlyInc_nodup (strictlyInc_range v))
  refine nodup_flatMap _ _ hA ?_ ?_
  · intro _ _; exact nodup_map_of_inj _ _ hB (fun _ _ _ _ h => by injection h)
  · intro A _ A' _ hne p hp hp'
    rw [List.mem_map] at hp hp'
    rcases hp with ⟨_, _, rfl⟩
    rcases hp' with ⟨_, _, heq⟩
    injection heq with hA_eq _
    exact hne hA_eq.symm

theorem mem_allKstCopies_props {v s t : Nat} {H : SimpleGraph v} {K : List Nat × List Nat}
    (hK : K ∈ allKstCopies H s t) :
    K.1.length = s ∧
    K.2.length = t ∧
    StrictlyInc K.1 ∧
    StrictlyInc K.2 ∧
    (∀ a ∈ K.1, a < v) ∧
    (∀ b ∈ K.2, b < v) ∧
    (∀ a ∈ K.1, a ∉ K.2) ∧
    (∀ a ∈ K.1, ∀ b ∈ K.2, H.adj a b) := by
  unfold allKstCopies at hK
  simp only [List.mem_filter, List.mem_flatMap, List.mem_map] at hK
  rcases hK with ⟨⟨A, hA, B, hB, rfl⟩, hcond⟩
  have hsubA := mem_sublistsOfLen_sublist hA
  have hsubB := mem_sublistsOfLen_sublist hB
  simp only [isKstCopyB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcond
  exact ⟨mem_sublistsOfLen_length hA,
         mem_sublistsOfLen_length hB,
         strictlyInc_of_sublist hsubA (strictlyInc_range v),
         strictlyInc_of_sublist hsubB (strictlyInc_range v),
         fun a ha => List.mem_range.mp (hsubA.subset ha),
         fun b hb => List.mem_range.mp (hsubB.subset hb),
         hcond.1,
         fun a ha b hb => by simpa [SimpleGraph.adjB, SimpleGraph.adj] using hcond.2 a ha b hb⟩

def IsMono {v : Nat} (_H : SimpleGraph v) (c : Edge -> Bool) (A B : List Nat) : Prop :=
  ∃ b : Bool, ∀ a ∈ A, ∀ x ∈ B, c (mkEdge a x) = b

def IsRamseyST {v : Nat} (H : SimpleGraph v) (s t : Nat) : Prop :=
  ∀ c : Edge -> Bool, ∃ K ∈ allKstCopies H s t, IsMono H c K.1 K.2

/-! ### Section 6: First-moment lower bound (`2^(s*t - 1) <= C_st H s t`) -/

def edgeInCopyB (K : List Nat × List Nat) (e : Edge) : Bool :=
  (decide (e.1 ∈ K.1) && decide (e.2 ∈ K.2)) ||
  (decide (e.1 ∈ K.2) && decide (e.2 ∈ K.1))

def allSameOnMask (target : Bool) : List Bool -> List Bool -> Bool
  | true :: ms, b :: bs => (b == target) && allSameOnMask target ms bs
  | false :: ms, _ :: bs => allSameOnMask target ms bs
  | _, _ => true

def isMonoOnMask (ms bs : List Bool) : Bool :=
  allSameOnMask true ms bs || allSameOnMask false ms bs

def countTrue : List Bool -> Nat
  | [] => 0
  | true :: ms => countTrue ms + 1
  | false :: ms => countTrue ms

theorem countTrue_le_length (ms : List Bool) : countTrue ms <= ms.length := by
  induction ms with
  | nil => simp [countTrue]
  | cons m ms ih => cases m <;> simp [countTrue] <;> omega

theorem countTrue_map {a : Type} (l : List a) (p : a -> Bool) :
    countTrue (l.map p) = (l.filter p).length := by
  induction l with
  | nil => simp [countTrue]
  | cons x xs ih => cases hx : p x <;> simp [countTrue, hx, ih]

theorem count_allSameOnMask (target : Bool) (ms : List Bool) :
    ((allBools ms.length).filter (fun bs => allSameOnMask target ms bs)).length =
    2 ^ (ms.length - countTrue ms) := by
  induction ms with
  | nil => simp [allBools, allSameOnMask, countTrue]
  | cons m ms ih =>
    simp only [List.length_cons, allBools, List.filter_append, List.length_append,
               List.filter_map, List.length_map]
    cases m with
    | true =>
      cases target with
      | true =>
        have h1 : (allBools ms.length).filter (fun bs => allSameOnMask true (true :: ms) (true :: bs)) =
                  (allBools ms.length).filter (fun bs => allSameOnMask true ms bs) := by simp [allSameOnMask]
        have h2 : (allBools ms.length).filter (fun bs => allSameOnMask true (true :: ms) (false :: bs)) = [] := by simp [allSameOnMask]
        change ((allBools ms.length).filter (fun bs => allSameOnMask true (true :: ms) (true :: bs))).length +
               ((allBools ms.length).filter (fun bs => allSameOnMask true (true :: ms) (false :: bs))).length = _
        rw [h1, h2, List.length_nil, Nat.add_zero, ih]; simp [countTrue]
      | false =>
        have h1 : (allBools ms.length).filter (fun bs => allSameOnMask false (true :: ms) (true :: bs)) = [] := by simp [allSameOnMask]
        have h2 : (allBools ms.length).filter (fun bs => allSameOnMask false (true :: ms) (false :: bs)) =
                  (allBools ms.length).filter (fun bs => allSameOnMask false ms bs) := by simp [allSameOnMask]
        change ((allBools ms.length).filter (fun bs => allSameOnMask false (true :: ms) (true :: bs))).length +
               ((allBools ms.length).filter (fun bs => allSameOnMask false (true :: ms) (false :: bs))).length = _
        rw [h1, h2, List.length_nil, Nat.zero_add, ih]; simp [countTrue]
    | false =>
      have h1 : (allBools ms.length).filter (fun bs => allSameOnMask target (false :: ms) (true :: bs)) =
                (allBools ms.length).filter (fun bs => allSameOnMask target ms bs) := by simp [allSameOnMask]
      have h2 : (allBools ms.length).filter (fun bs => allSameOnMask target (false :: ms) (false :: bs)) =
                (allBools ms.length).filter (fun bs => allSameOnMask target ms bs) := by simp [allSameOnMask]
      change ((allBools ms.length).filter (fun bs => allSameOnMask target (false :: ms) (true :: bs))).length +
             ((allBools ms.length).filter (fun bs => allSameOnMask target (false :: ms) (false :: bs))).length = _
      rw [h1, h2, ih]
      have hle := countTrue_le_length ms
      have hsub : ms.length + 1 - countTrue ms = (ms.length - countTrue ms) + 1 := by omega
      simp only [countTrue, hsub, Nat.pow_succ]; omega

theorem not_both_allSameOnMask (ms bs : List Bool) (hlen : bs.length = ms.length)
    (hpos : 1 <= countTrue ms) :
    ¬ (allSameOnMask true ms bs = true ∧ allSameOnMask false ms bs = true) := by
  induction ms generalizing bs with
  | nil => simp [countTrue] at hpos
  | cons m ms ih =>
    cases bs with
    | nil => cases hlen
    | cons b bs =>
      have hlen' := Nat.succ.inj hlen
      cases m with
      | true => cases b <;> simp [allSameOnMask]
      | false =>
        simp only [allSameOnMask]
        simp only [countTrue] at hpos
        exact ih bs hlen' hpos

theorem filter_or_disjoint_length {a : Type} (l : List a) (p q : a -> Bool)
    (hdisj : ∀ x ∈ l, ¬ (p x = true ∧ q x = true)) :
    (l.filter (fun x => p x || q x)).length =
    (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy => hdisj y (List.mem_cons_of_mem x hy))
    have hx := hdisj x List.mem_cons_self
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

theorem count_isMonoOnMask_mul (ms : List Bool) (hpos : 1 <= countTrue ms) :
    ((allBools ms.length).filter (fun bs => isMonoOnMask ms bs)).length *
      2 ^ (countTrue ms - 1) =
    2 ^ ms.length := by
  have hdisj : ∀ bs ∈ allBools ms.length,
      ¬ (allSameOnMask true ms bs = true ∧ allSameOnMask false ms bs = true) :=
    fun bs hbs => not_both_allSameOnMask ms bs (mem_allBools_iff.mp hbs) hpos
  have hsplit := filter_or_disjoint_length (allBools ms.length) _ _ hdisj
  rw [show (allBools ms.length).filter (fun bs => isMonoOnMask ms bs) =
           (allBools ms.length).filter (fun bs => allSameOnMask true ms bs || allSameOnMask false ms bs) from rfl,
      hsplit, count_allSameOnMask true ms, count_allSameOnMask false ms]
  have hle := countTrue_le_length ms
  have hexp : ms.length - countTrue ms + 1 + (countTrue ms - 1) = ms.length := by omega
  calc
    (2 ^ (ms.length - countTrue ms) + 2 ^ (ms.length - countTrue ms)) * 2 ^ (countTrue ms - 1)
        = (2 ^ (ms.length - countTrue ms) * 2) * 2 ^ (countTrue ms - 1) := by rw [Nat.mul_two]
    _ = 2 ^ (ms.length - countTrue ms + 1) * 2 ^ (countTrue ms - 1) := by rw [<- Nat.pow_succ]
    _ = 2 ^ (ms.length - countTrue ms + 1 + (countTrue ms - 1)) := by rw [<- Nat.pow_add]
    _ = 2 ^ ms.length := by rw [hexp]

def colorFromBools : List Edge -> List Bool -> Edge -> Bool
  | e' :: es, b :: bs, e => if e == e' then b else colorFromBools es bs e
  | _, _, _ => false

theorem allSameOnMask_of_colorFromBools (target : Bool) (edges : List Edge) (bs : List Bool)
    (p : Edge -> Bool)
    (hnd : edges.Nodup)
    (hlen : bs.length = edges.length)
    (h : ∀ e ∈ edges, p e = true -> colorFromBools edges bs e = target) :
    allSameOnMask target (edges.map p) bs = true := by
  induction edges generalizing bs with
  | nil => simp [allSameOnMask]
  | cons e0 es ih =>
    cases bs with
    | nil => cases hlen
    | cons b bs' =>
      have h0 := List.nodup_cons.mp hnd
      have hlen' := Nat.succ.inj hlen
      simp only [List.map_cons]
      cases hp0 : p e0 with
      | false =>
        simp only [allSameOnMask]
        apply ih bs' h0.2 hlen'
        intro e he hpe
        have hne : e ≠ e0 := fun heq => h0.1 (heq ▸ he)
        simpa [colorFromBools, hne] using h e (List.mem_cons_of_mem e0 he) hpe
      | true =>
        simp only [allSameOnMask, Bool.and_eq_true]
        refine ⟨by simpa [colorFromBools] using h e0 List.mem_cons_self hp0, ?_⟩
        apply ih bs' h0.2 hlen'
        intro e he hpe
        have hne : e ≠ e0 := fun heq => h0.1 (heq ▸ he)
        simpa [colorFromBools, hne] using h e (List.mem_cons_of_mem e0 he) hpe

theorem copy_edge_count_st {v s t : Nat} (H : SimpleGraph v) (K : List Nat × List Nat)
    (hK : K ∈ allKstCopies H s t) :
    (H.edges.filter (edgeInCopyB K)).length = s * t := by
  have ⟨hA_len, hB_len, hA_inc, hB_inc, _, _, hdisj, hadj⟩ := mem_allKstCopies_props hK
  let pairs := K.1.flatMap (fun a => K.2.map (fun b => (a, b)))
  have hpairs_nd : pairs.Nodup := by
    refine nodup_flatMap K.1 _ (strictlyInc_nodup hA_inc) ?_ ?_
    · intro _ _; exact nodup_map_of_inj K.2 _ (strictlyInc_nodup hB_inc) (fun _ _ _ _ h => by injection h)
    · intro a _ a' _ hne p hp hp'
      rw [List.mem_map] at hp hp'
      rcases hp with ⟨_, _, rfl⟩
      rcases hp' with ⟨_, _, heq⟩
      injection heq with ha _
      exact hne ha.symm
  have hpairs_len : pairs.length = s * t := by
    have haux : ∀ (l : List Nat), (l.flatMap (fun a => K.2.map (fun b => (a, b)))).length = l.length * K.2.length := by
      intro l
      induction l with
      | nil => simp
      | cons _ xs ih => simp [List.flatMap_cons, List.length_append, ih, Nat.succ_mul, Nat.add_comm]
    rw [haux K.1, hA_len, hB_len]
  have hle : pairs.length <= (H.edges.filter (edgeInCopyB K)).length := by
    refine length_le_of_inj pairs (H.edges.filter (edgeInCopyB K)) (fun p => mkEdge p.1 p.2) hpairs_nd ?_ ?_
    · intro p hp
      simp only [pairs, List.mem_flatMap, List.mem_map] at hp
      rcases hp with ⟨a, ha, b, hb, rfl⟩
      refine List.mem_filter.mpr ⟨hadj a ha b hb, ?_⟩
      unfold edgeInCopyB mkEdge
      split <;> simp [ha, hb]
    · intro p hp q hq heq
      simp only [pairs, List.mem_flatMap, List.mem_map] at hp hq
      rcases hp with ⟨a, ha, b, hb, rfl⟩
      rcases hq with ⟨c, hc, d, hd, rfl⟩
      rcases mkEdge_eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hd (hdisj a ha)
  have hge : (H.edges.filter (edgeInCopyB K)).length <= pairs.length := by
    have := length_le_of_nodup_subset (H.edges.filter (edgeInCopyB K))
      (pairs.map (fun p => mkEdge p.1 p.2)) (nodup_filter _ H.nodup) ?_
    · simpa using this
    · intro e he
      rcases List.mem_filter.mp he with ⟨he_mem, he_in⟩
      have hv := H.valid e he_mem
      simp only [edgeInCopyB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he_in
      rcases he_in with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine List.mem_map.mpr ⟨(e.1, e.2), ?_, mkEdge_eq_of_lt hv.1⟩
        simp only [pairs, List.mem_flatMap, List.mem_map]
        exact ⟨e.1, h1, e.2, h2, rfl⟩
      · refine List.mem_map.mpr ⟨(e.2, e.1), ?_, ?_⟩
        · simp only [pairs, List.mem_flatMap, List.mem_map]
          exact ⟨e.2, h2, e.1, h1, rfl⟩
        · rw [mkEdge_symm]; exact mkEdge_eq_of_lt hv.1
  exact Nat.le_antisymm (by rw [<- hpairs_len]; exact hge) (by rw [<- hpairs_len]; exact hle)

/-- First-moment counting bound for `K_{s,t}`: for all `1 <= s, 1 <= t`,
    if `H` is Ramsey for `K_{s,t}`, then `2^(s*t - 1) <= C_st H s t`. -/
theorem first_moment_lower_bound_st {v s t : Nat} (H : SimpleGraph v)
    (hs : 1 <= s) (ht : 1 <= t) (hR : IsRamseyST H s t) :
    2 ^ (s * t - 1) <= C_st H s t := by
  let copies := allKstCopies H s t
  let m := H.edges.length
  let rel : List Bool -> List Nat × List Nat -> Bool :=
    fun bs K => isMonoOnMask (H.edges.map (edgeInCopyB K)) bs
  have hst_pos : 1 <= s * t := Nat.mul_pos hs ht
  have hlow : ∀ bs ∈ allBools m, 1 <= (copies.filter (fun K => rel bs K)).length := by
    intro bs hbs
    have hlen := mem_allBools_iff.mp hbs
    rcases hR (colorFromBools H.edges bs) with ⟨K, hK, ⟨target, hmono⟩⟩
    have hmask : allSameOnMask target (H.edges.map (edgeInCopyB K)) bs = true := by
      apply allSameOnMask_of_colorFromBools target H.edges bs (edgeInCopyB K) H.nodup hlen
      intro e he hpe
      simp only [edgeInCopyB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpe
      have hv := H.valid e he
      rcases hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := hmono e.1 h1 e.2 h2; rwa [mkEdge_eq_of_lt hv.1] at this
      · have := hmono e.2 h2 e.1 h1; rw [mkEdge_symm, mkEdge_eq_of_lt hv.1] at this; exact this
    have hrel : rel bs K = true := by
      simp only [rel, isMonoOnMask, Bool.or_eq_true]
      cases target with
      | false => exact Or.inr hmask
      | true => exact Or.inl hmask
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hK, hrel⟩)
  have h1 : 2 ^ m <= sumList (allBools m) (fun bs => (copies.filter (fun K => rel bs K)).length) := by
    simpa [length_allBools] using mul_le_sumList (allBools m) _ 1 hlow
  have hswap := sumList_swap (allBools m) copies rel
  have h2 : 2 ^ m * 2 ^ (s * t - 1) <=
      sumList copies (fun K => ((allBools m).filter (fun bs => rel bs K)).length * 2 ^ (s * t - 1)) := by
    rw [sumList_mul_right]
    exact Nat.mul_le_mul_right (2 ^ (s * t - 1)) (hswap ▸ h1)
  have hterm : ∀ K ∈ copies,
      ((allBools m).filter (fun bs => rel bs K)).length * 2 ^ (s * t - 1) = 2 ^ m := by
    intro K hK
    have hct : countTrue (H.edges.map (edgeInCopyB K)) = s * t := by
      rw [countTrue_map]; exact copy_edge_count_st H K hK
    have hmlen : (H.edges.map (edgeInCopyB K)).length = m := by simp [m]
    simpa [rel, hct, hmlen] using count_isMonoOnMask_mul (H.edges.map (edgeInCopyB K)) (by omega)
  have hsum_eq :
      sumList copies (fun K => ((allBools m).filter (fun bs => rel bs K)).length * 2 ^ (s * t - 1)) =
      copies.length * 2 ^ m := by
    rw [<- sumList_const copies (2 ^ m)]
    exact Nat.le_antisymm
      (sumList_le_sumList copies (fun K hK => Nat.le_of_eq (hterm K hK)))
      (sumList_le_sumList copies (fun K hK => Nat.le_of_eq (hterm K hK).symm))
  have hfinal : 2 ^ (s * t - 1) * 2 ^ m <= copies.length * 2 ^ m := by
    rw [Nat.mul_comm (2 ^ (s * t - 1)) (2 ^ m)]
    exact hsum_eq ▸ h2
  exact Nat.le_of_mul_le_mul_right hfinal (Nat.pow_pos (by decide : 0 < 2))

/-! ### Section 7: Oriented-matching copy-counting upper bound (`C_st H s t * s! * t! <= (2*m)^t`) -/

def orientedFirst : List Edge -> List Bool -> List Nat
  | e :: es, true :: bs => e.1 :: orientedFirst es bs
  | e :: es, false :: bs => e.2 :: orientedFirst es bs
  | _, _ => []

def orientedSecond : List Edge -> List Bool -> List Nat
  | e :: es, true :: bs => e.2 :: orientedSecond es bs
  | e :: es, false :: bs => e.1 :: orientedSecond es bs
  | _, _ => []

theorem mem_orientedSecond_iff (M : List Edge) (A : List Nat) (x : Nat) :
    x ∈ orientedSecond M (M.map (fun e => decide (e.1 ∈ A))) ↔
    ∃ e ∈ M, (e.1 ∈ A ∧ x = e.2) ∨ (e.1 ∉ A ∧ x = e.1) := by
  induction M with
  | nil => simp [orientedSecond]
  | cons e es ih =>
    by_cases he : e.1 ∈ A
    · simp only [List.map_cons, he, decide_true, orientedSecond, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨e', he', hx⟩)
        · exact ⟨e, Or.inl rfl, Or.inl ⟨he, rfl⟩⟩
        · exact ⟨e', Or.inr he', hx⟩
      · rintro ⟨e', (rfl | he'), hx⟩
        · rcases hx with ⟨_, rfl⟩ | ⟨hn, _⟩
          · exact Or.inl rfl
          · exact absurd he hn
        · exact Or.inr ⟨e', he', hx⟩
    · simp only [List.map_cons, he, decide_false, orientedSecond, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨e', he', hx⟩)
        · exact ⟨e, Or.inl rfl, Or.inr ⟨he, rfl⟩⟩
        · exact ⟨e', Or.inr he', hx⟩
      · rintro ⟨e', (rfl | he'), hx⟩
        · rcases hx with ⟨hy, _⟩ | ⟨_, rfl⟩
          · exact absurd hy he
          · exact Or.inl rfl
        · exact Or.inr ⟨e', he', hx⟩

theorem mem_orientedFirst_exact (M : List Edge) (A : List Nat) (x : Nat) :
    x ∈ orientedFirst M (M.map (fun e => decide (e.1 ∈ A))) ↔
    ∃ e ∈ M, (e.1 ∈ A ∧ x = e.1) ∨ (e.1 ∉ A ∧ x = e.2) := by
  induction M with
  | nil => simp [orientedFirst]
  | cons e es ih =>
    by_cases he : e.1 ∈ A
    · simp only [List.map_cons, he, decide_true, orientedFirst, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨e', he', hx⟩)
        · exact ⟨e, Or.inl rfl, Or.inl ⟨he, rfl⟩⟩
        · exact ⟨e', Or.inr he', hx⟩
      · rintro ⟨e', (rfl | he'), hx⟩
        · rcases hx with ⟨_, rfl⟩ | ⟨hn, _⟩
          · exact Or.inl rfl
          · exact absurd he hn
        · exact Or.inr ⟨e', he', hx⟩
    · simp only [List.map_cons, he, decide_false, orientedFirst, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨e', he', hx⟩)
        · exact ⟨e, Or.inl rfl, Or.inr ⟨he, rfl⟩⟩
        · exact ⟨e', Or.inr he', hx⟩
      · rintro ⟨e', (rfl | he'), hx⟩
        · rcases hx with ⟨hy, _⟩ | ⟨_, rfl⟩
          · exact absurd hy he
          · exact Or.inl rfl
        · exact Or.inr ⟨e', he', hx⟩

/-- Oriented-matching incidence inequality for all `1 <= s <= t`:
    `C_st H s t * (t)_s <= choose m s * 2^s * choose (2*m) (t - s)`. -/
theorem oriented_matching_incidence_bound {v s t : Nat} (H : SimpleGraph v)
    (hs : 1 <= s) (hst : s <= t) :
    C_st H s t * descFact t s <=
    choose H.edgeCount s * 2 ^ s * choose (2 * H.edgeCount) (t - s) := by
  let copies := allKstCopies H s t
  let domain := copies.flatMap (fun K => (kPerms s K.2).map (fun q => (K, q)))
  let oms := (sublistsOfLen s H.edges).flatMap (fun M => (allBools s).map (fun bs => (M, bs)))
  let extras := sublistsOfLen (t - s) (activeVerts H)
  let codom := oms.flatMap (fun om => extras.map (fun R => (om, R)))
  let mkRaw (K : List Nat × List Nat) (q : List Nat) : List Edge :=
    (K.1.zip q).map (fun p => mkEdge p.1 p.2)
  let mkM (K : List Nat × List Nat) (q : List Nat) : List Edge :=
    H.edges.filter (fun e => decide (e ∈ mkRaw K q))
  let encode : (List Nat × List Nat) × List Nat -> (List Edge × List Bool) × List Nat :=
    fun p =>
      let K := p.1
      let q := p.2
      let M := mkM K q
      let bs := M.map (fun e => decide (e.1 ∈ K.1))
      let R := K.2.filter (fun b => decide (b ∉ q))
      ((M, bs), R)
  have hdom_len : domain.length = C_st H s t * descFact t s := by
    rw [length_flatMap_eq_sumList]
    have hconst : ∀ K ∈ copies, ((kPerms s K.2).map (fun q => (K, q))).length = descFact t s := by
      intro K hK
      have ⟨_, hB_len, _, _, _, _, _, _⟩ := mem_allKstCopies_props hK
      simp [length_kPerms, hB_len]
    rw [show sumList copies (fun K => ((kPerms s K.2).map (fun q => (K, q))).length) =
             copies.length * descFact t s by
          rw [<- sumList_const copies (descFact t s)]
          exact Nat.le_antisymm
            (sumList_le_sumList _ (fun K hK => Nat.le_of_eq (hconst K hK)))
            (sumList_le_sumList _ (fun K hK => Nat.le_of_eq (hconst K hK).symm))]
    rfl
  have hcodom_len : codom.length <= choose H.edgeCount s * 2 ^ s * choose (2 * H.edgeCount) (t - s) := by
    have homs_len : oms.length = choose H.edgeCount s * 2 ^ s := by
      rw [length_flatMap_eq_sumList]
      have hconst : ∀ M ∈ sublistsOfLen s H.edges, ((allBools s).map (fun bs => (M, bs))).length = 2 ^ s := by
        intro _ _; simp [length_allBools]
      rw [show sumList (sublistsOfLen s H.edges) (fun M => ((allBools s).map (fun bs => (M, bs))).length) =
               (sublistsOfLen s H.edges).length * 2 ^ s by
            rw [<- sumList_const _ (2 ^ s)]
            exact Nat.le_antisymm
              (sumList_le_sumList _ (fun M hM => Nat.le_of_eq (hconst M hM)))
              (sumList_le_sumList _ (fun M hM => Nat.le_of_eq (hconst M hM).symm)),
          length_sublistsOfLen]
      rfl
    have hcod_eq : codom.length = oms.length * extras.length := by
      rw [length_flatMap_eq_sumList]
      have hconst : ∀ om ∈ oms, (extras.map (fun R => (om, R))).length = extras.length := by
        intro _ _; simp
      rw [<- sumList_const oms extras.length]
      exact Nat.le_antisymm
        (sumList_le_sumList _ (fun om hom => Nat.le_of_eq (hconst om hom)))
        (sumList_le_sumList _ (fun om hom => Nat.le_of_eq (hconst om hom).symm))
    rw [hcod_eq, homs_len, length_sublistsOfLen]
    exact Nat.mul_le_mul_left _ (choose_mono_left (t - s) (activeVerts_length_le H))
  have hdom_nd : domain.Nodup := by
    refine nodup_flatMap copies _ (nodup_allKstCopies H s t) ?_ ?_
    · intro K hK
      have ⟨_, _, _, hB_inc, _, _, _, _⟩ := mem_allKstCopies_props hK
      exact nodup_map_of_inj _ _ (nodup_kPerms s K.2 (strictlyInc_nodup hB_inc))
        (fun _ _ _ _ h => by injection h)
    · intro K _ K' _ hne p hp hp'
      rw [List.mem_map] at hp hp'
      rcases hp with ⟨_, _, rfl⟩
      rcases hp' with ⟨_, _, heq⟩
      injection heq with hK_eq _
      exact hne hK_eq.symm
  have hraw_props : ∀ K q, K ∈ copies -> q ∈ kPerms s K.2 ->
      (mkM K q).length = s ∧
      (∀ e, e ∈ mkM K q ↔ e ∈ mkRaw K q) := by
    intro K q hK hq
    have ⟨hA_len, _, hA_inc, hB_inc, _, _, hdisj, hadj⟩ := mem_allKstCopies_props hK
    have ⟨hq_len, _, hq_sub⟩ := mem_kPerms_props (strictlyInc_nodup hB_inc) hq
    have hzip_len : K.1.length = q.length := by rw [hA_len, hq_len]
    have hraw_sub : ∀ e ∈ mkRaw K q, e ∈ H.edges := by
      intro e he
      rw [List.mem_map] at he
      rcases he with ⟨⟨a, b⟩, hab, rfl⟩
      exact hadj a (List.of_mem_zip hab).1 b (hq_sub b (List.of_mem_zip hab).2)
    have hraw_nd : (mkRaw K q).Nodup := by
      have hzip_nd : ∀ (A r : List Nat), A.Nodup -> (A.zip r).Nodup := by
        intro A r hndA
        induction A generalizing r with
        | nil => simp
        | cons a as ih =>
          cases r with
          | nil => simp
          | cons b bs =>
            have ha := List.nodup_cons.mp hndA
            simp only [List.zip_cons_cons, List.nodup_cons]
            exact ⟨fun hm => ha.1 (List.of_mem_zip hm).1, ih bs ha.2⟩
      refine nodup_map_of_inj (K.1.zip q) (fun p => mkEdge p.1 p.2) (hzip_nd K.1 q (strictlyInc_nodup hA_inc)) ?_
      intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
      rcases mkEdge_eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd (hq_sub a1 (List.of_mem_zip h2).2) (hdisj a1 (List.of_mem_zip h1).1)
    have hiff : ∀ e, e ∈ mkM K q ↔ e ∈ mkRaw K q := fun e => by
      simp only [mkM, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hraw_sub e h, h⟩⟩
    have hlen_eq := length_eq_of_nodup_iff (mkM K q) (mkRaw K q) (nodup_filter _ H.nodup) hraw_nd hiff
    have hraw_len : (mkRaw K q).length = s := by
      simp only [mkRaw, List.length_map, List.length_zip, hzip_len, Nat.min_self, hq_len]
    exact ⟨hlen_eq.trans hraw_len, hiff⟩
  have hmem : ∀ p ∈ domain, encode p ∈ codom := by
    intro p hp
    simp only [domain, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨K, hK, q, hq, rfl⟩
    have ⟨hA_len, hB_len, _, hB_inc, _, _, _, hadj⟩ := mem_allKstCopies_props hK
    have ⟨hq_len, hq_nd, hq_sub⟩ := mem_kPerms_props (strictlyInc_nodup hB_inc) hq
    have ⟨hm_len, _⟩ := hraw_props K q hK hq
    have hm_in_sub : mkM K q ∈ sublistsOfLen s H.edges := by
      rw [<- hm_len]; exact mem_sublistsOfLen_of_sublist List.filter_sublist
    have hbs_in : (mkM K q).map (fun e => decide (e.1 ∈ K.1)) ∈ allBools s :=
      mem_allBools_iff.mpr (by simp [hm_len])
    have hR_len : (K.2.filter (fun b => decide (b ∉ q))).length = t - s := by
      have hpart : ∀ (l : List Nat) (p : Nat -> Bool),
          (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
        intro l p
        induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.filter_cons, List.filter_cons]
          cases p x <;> simp <;> omega
      have hpart_K := hpart K.2 (fun b => decide (b ∈ q))
      have hq_in_K2_len : (K.2.filter (fun b => decide (b ∈ q))).length = s := by
        rw [<- hq_len]
        exact length_eq_of_nodup_iff _ q (nodup_filter _ (strictlyInc_nodup hB_inc)) hq_nd
          (fun b => by simp only [List.mem_filter, decide_eq_true_eq]
                       exact ⟨fun h => h.2, fun h => ⟨hq_sub b h, h⟩⟩)
      have hnot_eq : K.2.filter (fun b => decide (b ∉ q)) =
                     K.2.filter (fun b => !decide (b ∈ q)) := by
        congr 1
      rw [hnot_eq]; omega
    have hR_sub_active : (K.2.filter (fun b => decide (b ∉ q))).Sublist (activeVerts H) := by
      have hA_ne : ∃ a0, a0 ∈ K.1 := by
        cases hA : K.1 with
        | nil => simp [hA] at hA_len; omega
        | cons a0 _ => exact ⟨a0, List.mem_cons_self⟩
      rcases hA_ne with ⟨a0, ha0⟩
      have hmem_act : ∀ b ∈ K.2.filter (fun b => decide (b ∉ q)), b ∈ activeVerts H := by
        intro b hb
        exact mem_activeVerts_of_adj H (hadj a0 ha0 b (List.mem_filter.mp hb).1)
      have hsub_inc : StrictlyInc (K.2.filter (fun b => decide (b ∉ q))) :=
        strictlyInc_of_sublist List.filter_sublist hB_inc
      have hsub_of_inc : ∀ (l1 l2 : List Nat), StrictlyInc l1 -> StrictlyInc l2 ->
          (∀ x ∈ l1, x ∈ l2) -> l1.Sublist l2 := by
        intro l1 l2 h1 h2 hmem
        induction l2 generalizing l1 with
        | nil =>
          cases l1 with
          | nil => exact List.Sublist.slnil
          | cons a _ => exact absurd (hmem a List.mem_cons_self) List.not_mem_nil
        | cons y ys ih =>
          cases l1 with
          | nil => exact List.nil_sublist _
          | cons x xs =>
            have hx_in := hmem x List.mem_cons_self
            simp only [List.mem_cons] at hx_in
            rcases hx_in with rfl | hxs_in
            · have hxs_sub : ∀ z ∈ xs, z ∈ ys := by
                intro z hz
                rcases List.mem_cons.mp (hmem z (List.mem_cons_of_mem x hz)) with rfl | hzys
                · exact absurd (strictlyInc_head_lt h1 z hz) (Nat.lt_irrefl z)
                · exact hzys
              have h1' : StrictlyInc xs := by cases xs with | nil => exact trivial | cons _ _ => exact h1.2
              have h2' : StrictlyInc ys := by cases ys with | nil => exact trivial | cons _ _ => exact h2.2
              exact List.Sublist.cons_cons x (ih xs h1' h2' hxs_sub)
            · have hne_y : ∀ z ∈ x :: xs, z ≠ y := by
                intro z hz hzy
                subst hzy
                have hlt1 : z < x := strictlyInc_head_lt h2 x hxs_in
                simp only [List.mem_cons] at hz
                rcases hz with rfl | hz'
                · exact Nat.lt_irrefl _ hlt1
                · exact Nat.lt_irrefl _ (Nat.lt_trans hlt1 (strictlyInc_head_lt h1 z hz'))
              have hsub_ys : ∀ z ∈ x :: xs, z ∈ ys := by
                intro z hz
                rcases List.mem_cons.mp (hmem z hz) with rfl | hzys
                · exact absurd rfl (hne_y z hz)
                · exact hzys
              have h2' : StrictlyInc ys := by cases ys with | nil => exact trivial | cons _ _ => exact h2.2
              exact List.Sublist.cons y (ih (x :: xs) h1 h2' hsub_ys)
      exact hsub_of_inc _ _ hsub_inc (strictlyInc_sortNat _) hmem_act
    have hR_in_extras : K.2.filter (fun b => decide (b ∉ q)) ∈ extras := by
      show K.2.filter (fun b => decide (b ∉ q)) ∈ sublistsOfLen (t - s) (activeVerts H)
      rw [<- hR_len]; exact mem_sublistsOfLen_of_sublist hR_sub_active
    simp only [codom, oms, List.mem_flatMap, List.mem_map]
    exact ⟨(mkM K q, (mkM K q).map (fun e => decide (e.1 ∈ K.1))),
           ⟨mkM K q, hm_in_sub, _, hbs_in, rfl⟩,
           K.2.filter (fun b => decide (b ∉ q)), hR_in_extras, rfl⟩
  have hinj : ∀ p1 ∈ domain, ∀ p2 ∈ domain, encode p1 = encode p2 -> p1 = p2 := by
    intro p1 hp1 p2 hp2 heq
    simp only [domain, List.mem_flatMap, List.mem_map] at hp1 hp2
    rcases hp1 with ⟨K1, hK1, q1, hq1, rfl⟩
    rcases hp2 with ⟨K2, hK2, q2, hq2, rfl⟩
    have ⟨hA1_len, _, hA1_inc, hB1_inc, _, _, hD1, _⟩ := mem_allKstCopies_props hK1
    have ⟨hA2_len, _, hA2_inc, hB2_inc, _, _, hD2, _⟩ := mem_allKstCopies_props hK2
    have ⟨hq1_len, _, hq1_sub⟩ := mem_kPerms_props (strictlyInc_nodup hB1_inc) hq1
    have ⟨hq2_len, _, hq2_sub⟩ := mem_kPerms_props (strictlyInc_nodup hB2_inc) hq2
    have ⟨_, hM1_iff⟩ := hraw_props K1 q1 hK1 hq1
    have ⟨_, hM2_iff⟩ := hraw_props K2 q2 hK2 hq2
    injection heq with hom_eq hR_eq
    injection hom_eq with hM_eq hbs_eq
    have hK1_mem : ∀ x, x ∈ orientedFirst (mkM K1 q1) ((mkM K1 q1).map (fun e => decide (e.1 ∈ K1.1))) ↔ x ∈ K1.1 := by
      intro x
      rw [mem_orientedFirst_exact]
      constructor
      · rintro ⟨e, he, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
        · exact h1
        · rcases List.mem_map.mp ((hM1_iff e).mp he) with ⟨⟨a, b⟩, hab, hme⟩
          have ha := (List.of_mem_zip hab).1
          unfold mkEdge at hme
          split at hme
          · cases hme; exact absurd ha h1
          · cases hme; exact ha
      · intro hx
        have hlen1 : K1.1.length = q1.length := by rw [hA1_len, hq1_len]
        have hex : ∃ b ∈ q1, (x, b) ∈ K1.1.zip q1 := by
          have haux : ∀ (A r : List Nat), A.length = r.length -> x ∈ A -> ∃ b ∈ r, (x, b) ∈ A.zip r := by
            intro A r hl hxA
            induction A generalizing r with
            | nil => cases hxA
            | cons a as ih =>
              cases r with
              | nil => cases hl
              | cons b bs =>
                simp only [List.mem_cons] at hxA
                rcases hxA with rfl | hxs
                · exact ⟨b, List.mem_cons_self, List.mem_cons_self⟩
                · rcases ih bs (Nat.succ.inj hl) hxs with ⟨b', hb', hp'⟩
                  exact ⟨b', List.mem_cons_of_mem b hb', List.mem_cons_of_mem _ hp'⟩
          exact haux K1.1 q1 hlen1 hx
        rcases hex with ⟨b, hb, hab⟩
        have he_in : mkEdge x b ∈ mkM K1 q1 := (hM1_iff _).mpr (List.mem_map.mpr ⟨(x, b), hab, rfl⟩)
        refine ⟨mkEdge x b, he_in, ?_⟩
        unfold mkEdge
        split
        · exact Or.inl ⟨hx, rfl⟩
        · exact Or.inr ⟨fun h => hD1 b h (hq1_sub b hb), rfl⟩
    have hK2_mem : ∀ x, x ∈ orientedFirst (mkM K2 q2) ((mkM K2 q2).map (fun e => decide (e.1 ∈ K2.1))) ↔ x ∈ K2.1 := by
      intro x
      rw [mem_orientedFirst_exact]
      constructor
      · rintro ⟨e, he, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
        · exact h1
        · rcases List.mem_map.mp ((hM2_iff e).mp he) with ⟨⟨a, b⟩, hab, hme⟩
          have ha := (List.of_mem_zip hab).1
          unfold mkEdge at hme
          split at hme
          · cases hme; exact absurd ha h1
          · cases hme; exact ha
      · intro hx
        have hlen2 : K2.1.length = q2.length := by rw [hA2_len, hq2_len]
        have hex : ∃ b ∈ q2, (x, b) ∈ K2.1.zip q2 := by
          have haux : ∀ (A r : List Nat), A.length = r.length -> x ∈ A -> ∃ b ∈ r, (x, b) ∈ A.zip r := by
            intro A r hl hxA
            induction A generalizing r with
            | nil => cases hxA
            | cons a as ih =>
              cases r with
              | nil => cases hl
              | cons b bs =>
                simp only [List.mem_cons] at hxA
                rcases hxA with rfl | hxs
                · exact ⟨b, List.mem_cons_self, List.mem_cons_self⟩
                · rcases ih bs (Nat.succ.inj hl) hxs with ⟨b', hb', hp'⟩
                  exact ⟨b', List.mem_cons_of_mem b hb', List.mem_cons_of_mem _ hp'⟩
          exact haux K2.1 q2 hlen2 hx
        rcases hex with ⟨b, hb, hab⟩
        have he_in : mkEdge x b ∈ mkM K2 q2 := (hM2_iff _).mpr (List.mem_map.mpr ⟨(x, b), hab, rfl⟩)
        refine ⟨mkEdge x b, he_in, ?_⟩
        unfold mkEdge
        split
        · exact Or.inl ⟨hx, rfl⟩
        · exact Or.inr ⟨fun h => hD2 b h (hq2_sub b hb), rfl⟩
    have hM_eq' : mkM K1 q1 = mkM K2 q2 := hM_eq
    have hbs_eq' : (mkM K1 q1).map (fun e => decide (e.1 ∈ K1.1)) =
                   (mkM K2 q2).map (fun e => decide (e.1 ∈ K2.1)) := hbs_eq
    have hR_eq' : K1.2.filter (fun b => decide (b ∉ q1)) =
                  K2.2.filter (fun b => decide (b ∉ q2)) := hR_eq
    have hA_eq : K1.1 = K2.1 :=
      eq_of_strictlyInc_mem_iff hA1_inc hA2_inc (fun x => by
        rw [<- hK1_mem x, hbs_eq', hM_eq', hK2_mem x])
    have hB0_1 : ∀ x, x ∈ orientedSecond (mkM K1 q1) ((mkM K1 q1).map (fun e => decide (e.1 ∈ K1.1))) ↔ x ∈ q1 := by
      intro x
      rw [mem_orientedSecond_iff]
      constructor
      · rintro ⟨e, he, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
        · rcases List.mem_map.mp ((hM1_iff e).mp he) with ⟨⟨a, b⟩, hab, hme⟩
          have hb := (List.of_mem_zip hab).2
          unfold mkEdge at hme
          split at hme
          · cases hme; exact hb
          · cases hme; exact absurd h1 (fun h => hD1 b h (hq1_sub b hb))
        · rcases List.mem_map.mp ((hM1_iff e).mp he) with ⟨⟨a, b⟩, hab, hme⟩
          have ha := (List.of_mem_zip hab).1
          have hb := (List.of_mem_zip hab).2
          unfold mkEdge at hme
          split at hme
          · cases hme; exact absurd ha h1
          · cases hme; exact hb
      · intro hx
        have hlen1 : K1.1.length = q1.length := by rw [hA1_len, hq1_len]
        have hex : ∃ a ∈ K1.1, (a, x) ∈ K1.1.zip q1 := by
          have haux : ∀ (A r : List Nat), A.length = r.length -> x ∈ r -> ∃ a ∈ A, (a, x) ∈ A.zip r := by
            intro A r hl hxr
            induction A generalizing r with
            | nil => cases r with | nil => cases hxr | cons _ _ => cases hl
            | cons a as ih =>
              cases r with
              | nil => cases hxr
              | cons b bs =>
                simp only [List.mem_cons] at hxr
                rcases hxr with rfl | hxs
                · exact ⟨a, List.mem_cons_self, List.mem_cons_self⟩
                · rcases ih bs (Nat.succ.inj hl) hxs with ⟨a', ha', hp'⟩
                  exact ⟨a', List.mem_cons_of_mem a ha', List.mem_cons_of_mem _ hp'⟩
          exact haux K1.1 q1 hlen1 hx
        rcases hex with ⟨a, ha, hab⟩
        have he_in : mkEdge a x ∈ mkM K1 q1 := (hM1_iff _).mpr (List.mem_map.mpr ⟨(a, x), hab, rfl⟩)
        refine ⟨mkEdge a x, he_in, ?_⟩
        unfold mkEdge
        split
        · exact Or.inl ⟨ha, rfl⟩
        · exact Or.inr ⟨fun h => hD1 x h (hq1_sub x hx), rfl⟩
    have hB0_2 : ∀ x, x ∈ orientedSecond (mkM K2 q2) ((mkM K2 q2).map (fun e => decide (e.1 ∈ K2.1))) ↔ x ∈ q2 := by
      intro x
      rw [mem_orientedSecond_iff]
      constructor
      · rintro ⟨e, he, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
        · rcases List.mem_map.mp ((hM2_iff e).mp he) with ⟨⟨a, b⟩, hab, hme⟩
          have hb := (List.of_mem_zip hab).2
          unfold mkEdge at hme
          split at hme
          · cases hme; exact hb
          · cases hme; exact absurd h1 (fun h => hD2 b h (hq2_sub b hb))
        · rcases List.mem_map.mp ((hM2_iff e).mp he) with ⟨⟨a, b⟩, hab, hme⟩
          have ha := (List.of_mem_zip hab).1
          have hb := (List.of_mem_zip hab).2
          unfold mkEdge at hme
          split at hme
          · cases hme; exact absurd ha h1
          · cases hme; exact hb
      · intro hx
        have hlen2 : K2.1.length = q2.length := by rw [hA2_len, hq2_len]
        have hex : ∃ a ∈ K2.1, (a, x) ∈ K2.1.zip q2 := by
          have haux : ∀ (A r : List Nat), A.length = r.length -> x ∈ r -> ∃ a ∈ A, (a, x) ∈ A.zip r := by
            intro A r hl hxr
            induction A generalizing r with
            | nil => cases r with | nil => cases hxr | cons _ _ => cases hl
            | cons a as ih =>
              cases r with
              | nil => cases hxr
              | cons b bs =>
                simp only [List.mem_cons] at hxr
                rcases hxr with rfl | hxs
                · exact ⟨a, List.mem_cons_self, List.mem_cons_self⟩
                · rcases ih bs (Nat.succ.inj hl) hxs with ⟨a', ha', hp'⟩
                  exact ⟨a', List.mem_cons_of_mem a ha', List.mem_cons_of_mem _ hp'⟩
          exact haux K2.1 q2 hlen2 hx
        rcases hex with ⟨a, ha, hab⟩
        have he_in : mkEdge a x ∈ mkM K2 q2 := (hM2_iff _).mpr (List.mem_map.mpr ⟨(a, x), hab, rfl⟩)
        refine ⟨mkEdge a x, he_in, ?_⟩
        unfold mkEdge
        split
        · exact Or.inl ⟨ha, rfl⟩
        · exact Or.inr ⟨fun h => hD2 x h (hq2_sub x hx), rfl⟩
    have hq_mem_eq : ∀ x, x ∈ q1 ↔ x ∈ q2 := fun x => by
      rw [<- hB0_1 x, hbs_eq', hM_eq', hB0_2 x]
    have hB_eq : K1.2 = K2.2 :=
      eq_of_strictlyInc_mem_iff hB1_inc hB2_inc (fun x => by
        by_cases hxq1 : x ∈ q1
        · exact ⟨fun _ => hq2_sub x ((hq_mem_eq x).mp hxq1), fun _ => hq1_sub x hxq1⟩
        · have hxq2 : x ∉ q2 := fun h => hxq1 ((hq_mem_eq x).mpr h)
          constructor
          · intro hx1
            have hxR : x ∈ K1.2.filter (fun b => decide (b ∉ q1)) :=
              List.mem_filter.mpr ⟨hx1, by simp [hxq1]⟩
            exact (List.mem_filter.mp (hR_eq' ▸ hxR)).1
          · intro hx2
            have hxR : x ∈ K2.2.filter (fun b => decide (b ∉ q2)) :=
              List.mem_filter.mpr ⟨hx2, by simp [hxq2]⟩
            exact (List.mem_filter.mp (hR_eq'.symm ▸ hxR)).1)
    have hK_eq : K1 = K2 := by
      rcases K1 with ⟨a1, b1⟩
      rcases K2 with ⟨a2, b2⟩
      cases hA_eq; cases hB_eq; rfl
    have hq_eq : q1 = q2 := by
      have hiff : ∀ e, e ∈ mkRaw K1 q1 ↔ e ∈ mkRaw K1 q2 := fun e => by
        rw [<- hM1_iff e, hM_eq, hK_eq, hM2_iff e]
      have hzip_eq : ∀ (A r1 r2 : List Nat), A.Nodup ->
          (∀ a ∈ A, a ∉ r1) -> (∀ a ∈ A, a ∉ r2) ->
          A.length = r1.length -> A.length = r2.length ->
          (∀ e, e ∈ (A.zip r1).map (fun p => mkEdge p.1 p.2) ↔
                e ∈ (A.zip r2).map (fun p => mkEdge p.1 p.2)) -> r1 = r2 := by
        intro A r1 r2 hndA hDr1 hDr2 hl1 hl2 hiff
        induction A generalizing r1 r2 with
        | nil => rw [List.eq_nil_of_length_eq_zero hl1.symm, List.eq_nil_of_length_eq_zero hl2.symm]
        | cons a as ih =>
          cases r1 with
          | nil => cases hl1
          | cons b1 bs1 =>
            cases r2 with
            | nil => cases hl2
            | cons b2 bs2 =>
              have ha := List.nodup_cons.mp hndA
              have he1 : mkEdge a b1 ∈ ((a :: as).zip (b1 :: bs1)).map (fun p => mkEdge p.1 p.2) :=
                List.mem_map.mpr ⟨(a, b1), List.mem_cons_self, rfl⟩
              have he2 := (hiff _).mp he1
              have hb_eq : b1 = b2 := by
                rw [List.mem_map] at he2
                rcases he2 with ⟨⟨c, d⟩, hcd, hme⟩
                simp only [List.zip_cons_cons, List.mem_cons] at hcd
                rcases hcd with ⟨rfl, rfl⟩ | hcd'
                · rcases mkEdge_eq_iff.mp hme with ⟨_, rfl⟩ | ⟨rfl, _⟩
                  · rfl
                  · exact absurd List.mem_cons_self (hDr1 a List.mem_cons_self)
                · have hc := (List.of_mem_zip hcd').1
                  have hd := (List.of_mem_zip hcd').2
                  rcases mkEdge_eq_iff.mp hme with ⟨rfl, _⟩ | ⟨_, hda⟩
                  · exact absurd hc ha.1
                  · exact absurd (hda ▸ List.mem_cons_of_mem b2 hd) (hDr2 a List.mem_cons_self)
              subst hb_eq
              have hiff' : ∀ e, e ∈ (as.zip bs1).map (fun p => mkEdge p.1 p.2) ↔
                                e ∈ (as.zip bs2).map (fun p => mkEdge p.1 p.2) := by
                intro e
                have he := hiff e
                simp only [List.zip_cons_cons, List.map_cons, List.mem_cons] at he
                constructor
                · intro h1
                  rcases he.mp (Or.inr h1) with rfl | h2
                  · exfalso
                    rw [List.mem_map] at h1
                    rcases h1 with ⟨⟨c, d⟩, hcd, hme⟩
                    have hc := (List.of_mem_zip hcd).1
                    rcases mkEdge_eq_iff.mp hme with ⟨rfl, _⟩ | ⟨hcb, _⟩
                    · exact ha.1 hc
                    · exact hDr2 c (List.mem_cons_of_mem a hc) (hcb ▸ List.mem_cons_self)
                  · exact h2
                · intro h2
                  rcases he.mpr (Or.inr h2) with rfl | h1
                  · exfalso
                    rw [List.mem_map] at h2
                    rcases h2 with ⟨⟨c, d⟩, hcd, hme⟩
                    have hc := (List.of_mem_zip hcd).1
                    rcases mkEdge_eq_iff.mp hme with ⟨rfl, _⟩ | ⟨hcb, _⟩
                    · exact ha.1 hc
                    · exact hDr1 c (List.mem_cons_of_mem a hc) (hcb ▸ List.mem_cons_self)
                  · exact h1
              exact congrArg (b1 :: ·) (ih bs1 bs2 ha.2
                (fun x hx hxb => hDr1 x (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem b1 hxb))
                (fun x hx hxb => hDr2 x (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem b1 hxb))
                (Nat.succ.inj hl1) (Nat.succ.inj hl2) hiff')
      exact hzip_eq K1.1 q1 q2 (strictlyInc_nodup hA1_inc)
        (fun a ha har => hD1 a ha (hq1_sub a har))
        (fun a ha har => hD1 a ha (hK_eq ▸ hq2_sub a har))
        (by rw [hA1_len, hq1_len])
        (by rw [hA1_len, hq2_len])
        hiff
    rw [hK_eq, hq_eq]
  have hle := length_le_of_inj domain codom encode hdom_nd hmem hinj
  exact Nat.le_trans (by rw [<- hdom_len]; exact hle) hcodom_len

/-- Asymmetric copy-counting upper bound (all `1 <= s <= t`):
    `C_st H s t * s! * t! <= (2 * m)^t`. -/
theorem copy_count_upper_bound_st {v s t : Nat} (H : SimpleGraph v)
    (hs : 1 <= s) (hst : s <= t) :
    C_st H s t * fact s * fact t <= (2 * H.edgeCount) ^ t := by
  let m := H.edgeCount
  have h1 := oriented_matching_incidence_bound H hs hst
  have h2 : choose m s * fact s <= m ^ s := choose_mul_fact_le_pow m s
  have h3 : choose (2 * m) (t - s) * fact (t - s) <= (2 * m) ^ (t - s) :=
    choose_mul_fact_le_pow (2 * m) (t - s)
  have hfact : descFact t s * fact (t - s) = fact t := descFact_mul_fact_eq_fact t s hst
  have hpow : (2 * m) ^ s * (2 * m) ^ (t - s) = (2 * m) ^ t := by
    rw [<- Nat.pow_add]
    have : s + (t - s) = t := by omega
    rw [this]
  calc
    C_st H s t * fact s * fact t
        = C_st H s t * fact s * (descFact t s * fact (t - s)) := by rw [hfact]
    _ = (C_st H s t * descFact t s) * (fact s * fact (t - s)) := by
          rw [Nat.mul_assoc (C_st H s t) (fact s),
              Nat.mul_left_comm (fact s) (descFact t s) (fact (t - s)),
              <- Nat.mul_assoc]
    _ <= (choose m s * 2 ^ s * choose (2 * m) (t - s)) * (fact s * fact (t - s)) :=
          Nat.mul_le_mul_right (fact s * fact (t - s)) h1
    _ = (choose m s * fact s * 2 ^ s) * (choose (2 * m) (t - s) * fact (t - s)) := by
          have : choose m s * 2 ^ s * choose (2 * m) (t - s) * (fact s * fact (t - s)) =
                 choose m s * fact s * 2 ^ s * (choose (2 * m) (t - s) * fact (t - s)) := by
            ac_rfl
          exact this
    _ <= (m ^ s * 2 ^ s) * (2 * m) ^ (t - s) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right (2 ^ s) h2) h3
    _ = (2 * m) ^ s * (2 * m) ^ (t - s) := by
          rw [Nat.mul_comm (m ^ s) (2 ^ s), <- Nat.mul_pow]
    _ = (2 * m) ^ t := hpow

/-! ### Section 8: Combined asymmetric size Ramsey lower bounds -/

/-- Main asymmetric theorem (all `1 <= s <= t`):
    if `H` is Ramsey for `K_{s,t}`, then `2^(s*t - 1) * s! * t! <= (2 * m)^t`. -/
theorem erdos560_asym_lower_bound {v s t : Nat} (H : SimpleGraph v)
    (hs : 1 <= s) (hst : s <= t) (hR : IsRamseyST H s t) :
    2 ^ (s * t - 1) * fact s * fact t <= (2 * H.edgeCount) ^ t := by
  have ht : 1 <= t := Nat.le_trans hs hst
  have h1 := first_moment_lower_bound_st H hs ht hR
  have h2 := copy_count_upper_bound_st H hs hst
  exact Nat.le_trans
    (Nat.mul_le_mul_right (fact t) (Nat.mul_le_mul_right (fact s) h1))
    h2

/-- Size Ramsey formulation for all `1 <= s <= t`. -/
theorem hat_R_st_lower_bound {s t m : Nat} (hs : 1 <= s) (hst : s <= t)
    (hex : ∃ (v : Nat) (H : SimpleGraph v), H.edgeCount = m ∧ IsRamseyST H s t) :
    2 ^ (s * t - 1) * fact s * fact t <= (2 * m) ^ t := by
  rcases hex with ⟨_, H, hm, hR⟩
  rw [<- hm]
  exact erdos560_asym_lower_bound H hs hst hR

/-- Reduced integer-power form for all `2 <= s <= t`:
    `2^(s*t - t - 1) * s! * t! <= m^t`. -/
theorem hat_R_st_lower_bound_reduced {s t m : Nat} (hs : 2 <= s) (hst : s <= t)
    (hex : ∃ (v : Nat) (H : SimpleGraph v), H.edgeCount = m ∧ IsRamseyST H s t) :
    2 ^ (s * t - t - 1) * fact s * fact t <= m ^ t := by
  have h := hat_R_st_lower_bound (by omega : 1 <= s) hst hex
  have hge : t + 1 <= s * t := by
    have : 2 * t <= s * t := Nat.mul_le_mul_right t hs
    omega
  have hexp : s * t - 1 = t + (s * t - t - 1) := by omega
  rw [hexp, Nat.pow_add, Nat.mul_pow] at h
  have h' : 2 ^ t * (2 ^ (s * t - t - 1) * fact s * fact t) <= 2 ^ t * m ^ t := by
    calc
      2 ^ t * (2 ^ (s * t - t - 1) * fact s * fact t)
          = 2 ^ t * 2 ^ (s * t - t - 1) * fact s * fact t := by ac_rfl
      _ <= 2 ^ t * m ^ t := h
  exact Nat.le_of_mul_le_mul_left h' (Nat.pow_pos (by decide : 0 < 2))

end Erdos560Asym

/-! ### Axiom audit -/

#print axioms Erdos560Asym.first_moment_lower_bound_st
#print axioms Erdos560Asym.oriented_matching_incidence_bound
#print axioms Erdos560Asym.copy_count_upper_bound_st
#print axioms Erdos560Asym.erdos560_asym_lower_bound
#print axioms Erdos560Asym.hat_R_st_lower_bound
#print axioms Erdos560Asym.hat_R_st_lower_bound_reduced
