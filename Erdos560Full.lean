/-
Erdos #560: Full graph-theoretic formalization of the size Ramsey lower bound
for K_{n,n} in standalone Lean 4 (v4.37.1, zero Mathlib, -DautoImplicit=false).

For every n >= 1 and every finite simple graph H on v vertices with m edges:
If every 2-coloring of E(H) yields a monochromatic copy of K_{n,n}, then:

  (1) First moment:         2^(n*n - 1) <= C_nn H n
  (2) Matching incidence:   C_nn H n * fact n <= choose m n * 2^(n - 1)
  (3) Copy-count bound:     C_nn H n * (fact n)^2 <= 2^(n - 1) * m^n
  (4) Size Ramsey bound:    2^(n*n - 1) * (fact n)^2 <= 2^(n - 1) * m^n
  (5) Reduced integer form: 2^(n*(n - 1)) * (fact n)^2 <= m^n

Equivalently, hat R(K_{n,n}) >= 2^(n - 1) * (n!)^(2/n).

Hygiene: 0 sorry, 0 native_decide, std-3 axioms only (no Mathlib, no Std import).
-/

namespace Erdos560Full

/-! ### Section 1: Elementary arithmetic (`fact`, `descFact`, `choose`) -/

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

def choose : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, k + 1 => choose m k + choose m (k + 1)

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
  | cons _ xs ih =>
    simp [sumList, ih, Nat.succ_mul, Nat.add_comm]

theorem sumList_mul_right {a : Type} (l : List a) (f : a -> Nat) (c : Nat) :
    sumList l (fun x => f x * c) = sumList l f * c := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [sumList, ih, Nat.add_mul]

theorem sumList_le_sumList {a : Type} (l : List a) {f g : a -> Nat}
    (h : ∀ x ∈ l, f x <= g x) :
    sumList l f <= sumList l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [sumList]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem sumList_le_mul {a : Type} (l : List a) (f : a -> Nat) (c : Nat)
    (h : ∀ x ∈ l, f x <= c) :
    sumList l f <= l.length * c := by
  rw [<- sumList_const l c]
  exact sumList_le_sumList l h

theorem mul_le_sumList {a : Type} (l : List a) (f : a -> Nat) (c : Nat)
    (h : ∀ x ∈ l, c <= f x) :
    l.length * c <= sumList l f := by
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

theorem length_le_of_surj {a b : Type} [DecidableEq b] (l1 : List a) (l2 : List b) (f : a -> b)
    (hnd2 : l2.Nodup)
    (hsurj : ∀ y ∈ l2, ∃ x ∈ l1, f x = y) :
    l2.length <= l1.length := by
  have hsub : ∀ y ∈ l2, y ∈ l1.map f := by
    intro y hy
    rcases hsurj y hy with ⟨x, hx, rfl⟩
    exact List.mem_map_of_mem hx
  have hlen := length_le_of_nodup_subset l2 (l1.map f) hnd2 hsub
  simpa using hlen

theorem length_eq_of_nodup_iff {a : Type} [DecidableEq a] (s t : List a)
    (hnds : s.Nodup) (hndt : t.Nodup) (hiff : ∀ x, x ∈ s ↔ x ∈ t) :
    s.length = t.length :=
  Nat.le_antisymm
    (length_le_of_nodup_subset s t hnds (fun x hx => (hiff x).mp hx))
    (length_le_of_nodup_subset t s hndt (fun x hx => (hiff x).mpr hx))

theorem nodup_filter {a : Type} {l : List a} (p : a -> Bool) (hnd : l.Nodup) :
    (l.filter p).Nodup :=
  hnd.sublist (List.filter_sublist)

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
    cases k with
    | zero => simp [sublistsOfLen, choose]
    | succ k => simp [sublistsOfLen, choose]
  | cons x xs ih =>
    cases k with
    | zero => simp [sublistsOfLen, choose]
    | succ k =>
      simp [sublistsOfLen, choose, ih k, ih (k + 1)]

theorem mem_sublistsOfLen_length {a : Type} {k : Nat} {l s : List a}
    (h : s ∈ sublistsOfLen k l) : s.length = k := by
  induction l generalizing k s with
  | nil =>
    cases k with
    | zero =>
      simp [sublistsOfLen] at h
      subst h
      rfl
    | succ k => simp [sublistsOfLen] at h
  | cons x xs ih =>
    cases k with
    | zero =>
      simp [sublistsOfLen] at h
      subst h
      rfl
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
    | zero =>
      simp [sublistsOfLen] at h
      subst h
      exact List.Sublist.slnil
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
  | nil =>
    cases k with
    | zero => simp [sublistsOfLen]
    | succ k => simp [sublistsOfLen]
  | cons x xs ih =>
    cases k with
    | zero => simp [sublistsOfLen]
    | succ k =>
      have hx := List.nodup_cons.mp hnd
      simp only [sublistsOfLen, List.nodup_append]
      refine ⟨?_, ih (k + 1) hx.2, ?_⟩
      · exact nodup_map_of_inj (sublistsOfLen k xs) (x :: ·) (ih k hx.2)
          (fun _ _ _ _ h => by injection h)
      · intro s hs t ht heq
        rw [List.mem_map] at hs
        rcases hs with ⟨s', _, rfl⟩
        have hxt : x ∈ t := heq ▸ List.mem_cons_self
        have hsub : t.Sublist xs := mem_sublistsOfLen_sublist ht
        exact hx.1 (hsub.subset hxt)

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
  | nil =>
    simp [insertEverywhere] at hp
    subst hp
    intro z
    simp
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
  | nil =>
    simp [insertEverywhere] at hp
    subst hp
    rfl
  | cons y ys ih =>
    simp [insertEverywhere] at hp
    rcases hp with rfl | ⟨p', hp', rfl⟩
    · rfl
    · simp [ih hp']

theorem mem_insertEverywhere_nodup {a : Type} {x : a} {l p : List a}
    (hp : p ∈ insertEverywhere x l) (hxl : x ∉ l) (hnd : l.Nodup) : p.Nodup := by
  induction l generalizing p with
  | nil =>
    simp [insertEverywhere] at hp
    subst hp
    simp
  | cons y ys ih =>
    simp [insertEverywhere] at hp
    have hy := List.nodup_cons.mp hnd
    have hxy : x ≠ y := fun h => hxl (h ▸ List.mem_cons_self)
    have hxys : x ∉ ys := fun h => hxl (List.mem_cons_of_mem y h)
    rcases hp with rfl | ⟨p', hp', rfl⟩
    · exact List.nodup_cons.mpr ⟨hxl, hnd⟩
    · refine List.nodup_cons.mpr ⟨?_, ih hp' hxys hy.2⟩
      intro hyp
      have := (mem_insertEverywhere_mem_iff hp' y).mp hyp
      rcases this with rfl | hys
      · exact hxy rfl
      · exact hy.1 hys

theorem erase_of_mem_insertEverywhere {a : Type} [DecidableEq a] {x : a} :
    ∀ {l p : List a}, x ∉ l -> p ∈ insertEverywhere x l -> p.erase x = l
  | [], p, _, hp => by
    simp [insertEverywhere] at hp
    subst hp
    simp
  | y :: ys, p, hxl, hp => by
    have hxy : x ≠ y := fun h => hxl (h ▸ List.mem_cons_self)
    have hxys : x ∉ ys := fun h => hxl (List.mem_cons_of_mem y h)
    simp [insertEverywhere] at hp
    rcases hp with rfl | ⟨p', hp', rfl⟩
    · simp [List.erase_cons_head]
    · rw [List.erase_cons_tail (by
        intro h
        exact hxy (beq_iff_eq.mp h).symm)]
      exact congrArg (y :: ·) (erase_of_mem_insertEverywhere hxys hp')

theorem nodup_insertEverywhere {a : Type} (x : a) (l : List a) (hxl : x ∉ l) :
    (insertEverywhere x l).Nodup := by
  induction l with
  | nil => simp [insertEverywhere]
  | cons y ys ih =>
    have hxy : x ≠ y := fun h => hxl (h ▸ List.mem_cons_self)
    have hxys : x ∉ ys := fun h => hxl (List.mem_cons_of_mem y h)
    simp only [insertEverywhere, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨_, _, heq⟩
      injection heq with h
      exact hxy h.symm
    · exact nodup_map_of_inj (insertEverywhere x ys) (y :: ·) (ih hxys)
        (fun _ _ _ _ h => by injection h)

def perms {a : Type} : List a -> List (List a)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertEverywhere x)

theorem mem_perms_props {a : Type} {l p : List a} (hnd : l.Nodup) (hp : p ∈ perms l) :
    p.length = l.length ∧ p.Nodup ∧ (∀ z, z ∈ p ↔ z ∈ l) := by
  induction l generalizing p with
  | nil =>
    simp [perms] at hp
    subst hp
    simp
  | cons x xs ih =>
    have hx := List.nodup_cons.mp hnd
    simp [perms, List.mem_flatMap] at hp
    rcases hp with ⟨q, hq, hpq⟩
    have ⟨hlen, hndq, hmemq⟩ := ih hx.2 hq
    have hxq : x ∉ q := fun h => hx.1 ((hmemq x).mp h)
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_insertEverywhere_length hpq, hlen]; rfl
    · exact mem_insertEverywhere_nodup hpq hxq hndq
    · intro z
      rw [mem_insertEverywhere_mem_iff hpq z, List.mem_cons, hmemq z]

theorem length_perms {a : Type} (l : List a) : (perms l).length = fact l.length := by
  have hlen_all : ∀ (xs : List a) (p : List a), p ∈ perms xs -> p.length = xs.length := by
    intro xs
    induction xs with
    | nil =>
      intro p hp
      simp [perms] at hp
      subst hp
      rfl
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
      have e1 : r.erase x = p := erase_of_mem_insertEverywhere hxp hrp
      have e2 : r.erase x = q := erase_of_mem_insertEverywhere hxq hrq
      exact hpq (e1.symm.trans e2)

def allBools : Nat -> List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBools n).map (true :: ·) ++ (allBools n).map (false :: ·)

theorem length_allBools (n : Nat) : (allBools n).length = 2 ^ n := by
  induction n with
  | zero => simp [allBools]
  | succ n ih =>
    simp [allBools, ih, Nat.pow_succ, Nat.mul_succ]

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
  | zero =>
    simp [allBools]
  | succ n ih =>
    cases bs with
    | nil => simp [allBools]
    | cons b rest =>
      simp only [allBools, List.mem_append, List.mem_map, List.length_cons, Nat.add_right_cancel_iff]
      cases b with
      | true =>
        constructor
        · rintro (⟨r, hr, heq⟩ | ⟨_, _, heq⟩)
          · injection heq with _ h
            exact ih.mp (h ▸ hr)
          · injection heq with h
            cases h
        · intro h
          exact Or.inl ⟨rest, ih.mpr h, rfl⟩
      | false =>
        constructor
        · rintro (⟨_, _, heq⟩ | ⟨r, hr, heq⟩)
          · injection heq with h
            cases h
          · injection heq with _ h
            exact ih.mp (h ▸ hr)
        · intro h
          exact Or.inr ⟨rest, ih.mpr h, rfl⟩

/-! ### Section 4: Strictly increasing `List Nat` and insertion sort -/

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
      have hlt : a < a := strictlyInc_head_lt h a ha
      exact Nat.lt_irrefl a hlt

theorem strictlyInc_of_sublist {s l : List Nat} (hsub : s.Sublist l) (h : StrictlyInc l) :
    StrictlyInc s := by
  induction hsub with
  | slnil => exact trivial
  | cons a hs ih =>
    rename_i s' l'
    have htail : StrictlyInc l' := by
      cases l' with
      | nil => exact trivial
      | cons b rest =>
        cases rest with
        | nil => exact trivial
        | cons c rest2 => exact h.2
    exact ih htail
  | cons_cons a hs ih =>
    rename_i s' l'
    cases s' with
    | nil => exact trivial
    | cons b srest =>
      have hl_inc : StrictlyInc l' := by
        cases l' with
        | nil => exact trivial
        | cons c lrest => exact h.2
      refine ⟨?_, ih hl_inc⟩
      have hb_in : b ∈ l' := hs.subset List.mem_cons_self
      exact strictlyInc_head_lt h b hb_in

theorem strictlyInc_range (n : Nat) : StrictlyInc (List.range n) := by
  have haux : ∀ (start len : Nat), StrictlyInc (List.range' start len) := by
    intro start len
    induction len generalizing start with
    | zero => exact trivial
    | succ len ih =>
      cases len with
      | zero => exact trivial
      | succ len =>
        simp only [List.range']
        exact ⟨Nat.lt_succ_self start, ih (start + 1)⟩
  rw [List.range_eq_range']
  exact haux 0 n

theorem eq_of_strictlyInc_mem_iff {s t : List Nat} (hs : StrictlyInc s) (ht : StrictlyInc t)
    (hiff : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons b _ =>
      have := (hiff b).mpr List.mem_cons_self
      cases this
  | cons a as ih =>
    cases t with
    | nil =>
      have := (hiff a).mp List.mem_cons_self
      cases this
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
      have hs' : StrictlyInc as := by
        cases as with
        | nil => exact trivial
        | cons _ _ => exact hs.2
      have ht' : StrictlyInc bs := by
        cases bs with
        | nil => exact trivial
        | cons _ _ => exact ht.2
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

theorem strictlyInc_insertNat (x : Nat) {l : List Nat} (h : StrictlyInc l) :
    StrictlyInc (insertNat x l) := by
  induction l with
  | nil => exact trivial
  | cons y ys ih =>
    simp only [insertNat]
    split
    · rename_i hlt
      exact ⟨hlt, h⟩
    · split
      · exact h
      · rename_i hnotlt hnoteq
        have hyx : y < x := by
          have hne : x ≠ y := by simpa using hnoteq
          omega
        have hys : StrictlyInc ys := by
          cases ys with
          | nil => exact trivial
          | cons _ _ => exact h.2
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
  | cons x xs ih =>
    simp only [sortNat, mem_insertNat_iff, ih, List.mem_cons]

theorem strictlyInc_sortNat (l : List Nat) : StrictlyInc (sortNat l) := by
  induction l with
  | nil => exact trivial
  | cons x xs ih => exact strictlyInc_insertNat x ih

/-! ### Section 5: Finite simple graphs, `K_{n,n}` copies, and Ramsey property -/

abbrev Edge := Nat × Nat

def mkEdge (a b : Nat) : Edge :=
  if a < b then (a, b) else (b, a)

theorem mkEdge_symm (a b : Nat) : mkEdge a b = mkEdge b a := by
  unfold mkEdge
  by_cases h1 : a < b
  · have h2 : ¬ b < a := by omega
    simp [h1, h2]
  · by_cases h2 : b < a
    · simp [h1, h2]
    · have : a = b := by omega
      subst this
      simp

theorem mkEdge_eq_of_lt {a b : Nat} (h : a < b) : mkEdge a b = (a, b) := by
  simp [mkEdge, h]

theorem mkEdge_fst_lt_snd {a b : Nat} (hne : a ≠ b) : (mkEdge a b).1 < (mkEdge a b).2 := by
  unfold mkEdge
  split <;> omega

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

/-- A finite simple graph on vertex set `{0, 1, ..., v - 1}`.
    Each undirected edge `{u, w}` is stored canonically as `(u, w)` with `u < w < v`,
    with no duplicates, so `H.edges.length` is literally `|E(H)|`. -/
structure SimpleGraph (v : Nat) where
  edges : List Edge
  nodup : edges.Nodup
  valid : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < v

def SimpleGraph.edgeCount {v : Nat} (H : SimpleGraph v) : Nat := H.edges.length

def SimpleGraph.adj {v : Nat} (H : SimpleGraph v) (a b : Nat) : Prop :=
  mkEdge a b ∈ H.edges

def SimpleGraph.adjB {v : Nat} (H : SimpleGraph v) (a b : Nat) : Bool :=
  decide (mkEdge a b ∈ H.edges)

theorem SimpleGraph.adj_symm {v : Nat} (H : SimpleGraph v) {a b : Nat} :
    H.adj a b ↔ H.adj b a := by
  simp [SimpleGraph.adj, mkEdge_symm]

theorem SimpleGraph.adj_irrefl {v : Nat} (H : SimpleGraph v) (a : Nat) :
    ¬ H.adj a a := by
  intro h
  have hv := H.valid (mkEdge a a) h
  simp [mkEdge] at hv

/-- Canonical predicate for an unordered `K_{n,n}` copy `{A, B}` in `H`.
    `A` and `B` are disjoint, strictly increasing lists of length `n` in `{0, ..., v-1}`,
    every pair `(a, b) ∈ A × B` is an edge of `H`, and for `n >= 1`, `A.head < B.head`
    so each unordered bipartition `{A, B}` is counted once. -/
def isKnnCopyB {v : Nat} (H : SimpleGraph v) (A B : List Nat) : Bool :=
  A.all (fun a => decide (a ∉ B)) &&
  A.all (fun a => B.all (fun b => H.adjB a b)) &&
  match A, B with
  | a :: _, b :: _ => decide (a < b)
  | _, _ => true

def allKnnCopies {v : Nat} (H : SimpleGraph v) (n : Nat) : List (List Nat × List Nat) :=
  let sets := sublistsOfLen n (List.range v)
  (sets.flatMap (fun A => sets.map (fun B => (A, B)))).filter (fun p => isKnnCopyB H p.1 p.2)

/-- Number of unordered copies of `K_{n,n}` in `H`. -/
def C_nn {v : Nat} (H : SimpleGraph v) (n : Nat) : Nat :=
  (allKnnCopies H n).length

theorem nodup_allKnnCopies {v : Nat} (H : SimpleGraph v) (n : Nat) :
    (allKnnCopies H n).Nodup := by
  unfold allKnnCopies
  apply nodup_filter
  have hsets : (sublistsOfLen n (List.range v)).Nodup :=
    nodup_sublistsOfLen n (List.range v) (strictlyInc_nodup (strictlyInc_range v))
  refine nodup_flatMap _ _ hsets ?_ ?_
  · intro A _
    exact nodup_map_of_inj _ _ hsets (fun _ _ _ _ h => by injection h)
  · intro A _ A' _ hne p hp hp'
    rw [List.mem_map] at hp hp'
    rcases hp with ⟨B, _, rfl⟩
    rcases hp' with ⟨B', _, heq⟩
    injection heq with hA _
    exact hne hA.symm

theorem mem_allKnnCopies_props {v n : Nat} {H : SimpleGraph v} {K : List Nat × List Nat}
    (hK : K ∈ allKnnCopies H n) :
    K.1.length = n ∧
    K.2.length = n ∧
    StrictlyInc K.1 ∧
    StrictlyInc K.2 ∧
    (∀ a ∈ K.1, a < v) ∧
    (∀ b ∈ K.2, b < v) ∧
    (∀ a ∈ K.1, a ∉ K.2) ∧
    (∀ a ∈ K.1, ∀ b ∈ K.2, H.adj a b) ∧
    (match K.1, K.2 with | a :: _, b :: _ => a < b | _, _ => True) := by
  unfold allKnnCopies at hK
  simp only [List.mem_filter, List.mem_flatMap, List.mem_map] at hK
  rcases hK with ⟨⟨A, hA, B, hB, rfl⟩, hcond⟩
  have hsubA : A.Sublist (List.range v) := mem_sublistsOfLen_sublist hA
  have hsubB : B.Sublist (List.range v) := mem_sublistsOfLen_sublist hB
  simp only [isKnnCopyB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcond
  refine ⟨mem_sublistsOfLen_length hA,
          mem_sublistsOfLen_length hB,
          strictlyInc_of_sublist hsubA (strictlyInc_range v),
          strictlyInc_of_sublist hsubB (strictlyInc_range v),
          fun a ha => List.mem_range.mp (hsubA.subset ha),
          fun b hb => List.mem_range.mp (hsubB.subset hb),
          hcond.1.1,
          fun a ha b hb => by simpa [SimpleGraph.adjB, SimpleGraph.adj] using hcond.1.2 a ha b hb,
          ?_⟩
  cases A with
  | nil => exact trivial
  | cons a _ =>
    cases B with
    | nil => exact trivial
    | cons b _ => simpa using hcond.2

/-- A 2-coloring `c : Edge -> Bool` makes a copy `(A, B)` monochromatic if all edges
    between `A` and `B` receive the same color. -/
def IsMono {v : Nat} (_H : SimpleGraph v) (c : Edge -> Bool) (A B : List Nat) : Prop :=
  ∃ b : Bool, ∀ a ∈ A, ∀ x ∈ B, c (mkEdge a x) = b

/-- `H` is Ramsey for `K_{n,n}` if every 2-coloring of `E(H)` yields a monochromatic
    copy of `K_{n,n}`. -/
def IsRamsey {v : Nat} (H : SimpleGraph v) (n : Nat) : Prop :=
  ∀ c : Edge -> Bool, ∃ K ∈ allKnnCopies H n, IsMono H c K.1 K.2

/-! ### Section 6: First-moment lower bound (`2^(n*n - 1) <= C_nn H n`) -/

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
  | cons m ms ih =>
    cases m <;> simp [countTrue] <;> omega

theorem countTrue_map {a : Type} (l : List a) (p : a -> Bool) :
    countTrue (l.map p) = (l.filter p).length := by
  induction l with
  | nil => simp [countTrue]
  | cons x xs ih =>
    cases hx : p x <;> simp [countTrue, hx, ih]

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
                  (allBools ms.length).filter (fun bs => allSameOnMask true ms bs) := by
          simp [allSameOnMask]
        have h2 : (allBools ms.length).filter (fun bs => allSameOnMask true (true :: ms) (false :: bs)) = [] := by
          simp [allSameOnMask]
        change ((allBools ms.length).filter (fun bs => allSameOnMask true (true :: ms) (true :: bs))).length +
               ((allBools ms.length).filter (fun bs => allSameOnMask true (true :: ms) (false :: bs))).length = _
        rw [h1, h2, List.length_nil, Nat.add_zero, ih]
        simp [countTrue]
      | false =>
        have h1 : (allBools ms.length).filter (fun bs => allSameOnMask false (true :: ms) (true :: bs)) = [] := by
          simp [allSameOnMask]
        have h2 : (allBools ms.length).filter (fun bs => allSameOnMask false (true :: ms) (false :: bs)) =
                  (allBools ms.length).filter (fun bs => allSameOnMask false ms bs) := by
          simp [allSameOnMask]
        change ((allBools ms.length).filter (fun bs => allSameOnMask false (true :: ms) (true :: bs))).length +
               ((allBools ms.length).filter (fun bs => allSameOnMask false (true :: ms) (false :: bs))).length = _
        rw [h1, h2, List.length_nil, Nat.zero_add, ih]
        simp [countTrue]
    | false =>
      have h1 : (allBools ms.length).filter (fun bs => allSameOnMask target (false :: ms) (true :: bs)) =
                (allBools ms.length).filter (fun bs => allSameOnMask target ms bs) := by
        simp [allSameOnMask]
      have h2 : (allBools ms.length).filter (fun bs => allSameOnMask target (false :: ms) (false :: bs)) =
                (allBools ms.length).filter (fun bs => allSameOnMask target ms bs) := by
        simp [allSameOnMask]
      change ((allBools ms.length).filter (fun bs => allSameOnMask target (false :: ms) (true :: bs))).length +
             ((allBools ms.length).filter (fun bs => allSameOnMask target (false :: ms) (false :: bs))).length = _
      rw [h1, h2, ih]
      have hle : countTrue ms <= ms.length := countTrue_le_length ms
      have hsub : ms.length + 1 - countTrue ms = (ms.length - countTrue ms) + 1 := by omega
      simp only [countTrue, hsub, Nat.pow_succ]
      omega

theorem not_both_allSameOnMask (ms bs : List Bool) (hlen : bs.length = ms.length)
    (hpos : 1 <= countTrue ms) :
    ¬ (allSameOnMask true ms bs = true ∧ allSameOnMask false ms bs = true) := by
  induction ms generalizing bs with
  | nil => simp [countTrue] at hpos
  | cons m ms ih =>
    cases bs with
    | nil => cases hlen
    | cons b bs =>
      have hlen' : bs.length = ms.length := Nat.succ.inj hlen
      cases m with
      | true =>
        cases b <;> simp [allSameOnMask]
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
  have hsplit : ((allBools ms.length).filter (fun bs => isMonoOnMask ms bs)).length =
      ((allBools ms.length).filter (fun bs => allSameOnMask true ms bs)).length +
      ((allBools ms.length).filter (fun bs => allSameOnMask false ms bs)).length :=
    filter_or_disjoint_length (allBools ms.length) _ _ hdisj
  rw [hsplit, count_allSameOnMask true ms, count_allSameOnMask false ms]
  have hle : countTrue ms <= ms.length := countTrue_le_length ms
  have hexp : ms.length - countTrue ms + 1 + (countTrue ms - 1) = ms.length := by omega
  calc
    (2 ^ (ms.length - countTrue ms) + 2 ^ (ms.length - countTrue ms)) * 2 ^ (countTrue ms - 1)
        = (2 ^ (ms.length - countTrue ms) * 2) * 2 ^ (countTrue ms - 1) := by
          rw [Nat.mul_two]
    _ = 2 ^ (ms.length - countTrue ms + 1) * 2 ^ (countTrue ms - 1) := by
          rw [<- Nat.pow_succ]
    _ = 2 ^ (ms.length - countTrue ms + 1 + (countTrue ms - 1)) := by
          rw [<- Nat.pow_add]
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
      have hlen' : bs'.length = es.length := Nat.succ.inj hlen
      simp only [List.map_cons]
      cases hp0 : p e0 with
      | false =>
        simp only [allSameOnMask]
        apply ih bs' h0.2 hlen'
        intro e he hpe
        have hne : e ≠ e0 := fun heq => h0.1 (heq ▸ he)
        have hc := h e (List.mem_cons_of_mem e0 he) hpe
        simpa [colorFromBools, hne] using hc
      | true =>
        simp only [allSameOnMask, Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · have hc := h e0 List.mem_cons_self hp0
          simpa [colorFromBools] using hc
        · apply ih bs' h0.2 hlen'
          intro e he hpe
          have hne : e ≠ e0 := fun heq => h0.1 (heq ▸ he)
          have hc := h e (List.mem_cons_of_mem e0 he) hpe
          simpa [colorFromBools, hne] using hc

theorem copy_edge_count {v n : Nat} (H : SimpleGraph v) (K : List Nat × List Nat)
    (hK : K ∈ allKnnCopies H n) :
    (H.edges.filter (edgeInCopyB K)).length = n * n := by
  have ⟨hA_len, hB_len, hA_inc, hB_inc, _, _, hdisj, hadj, _⟩ := mem_allKnnCopies_props hK
  have hA_nd : K.1.Nodup := strictlyInc_nodup hA_inc
  have hB_nd : K.2.Nodup := strictlyInc_nodup hB_inc
  let pairs := K.1.flatMap (fun a => K.2.map (fun b => (a, b)))
  have hpairs_nd : pairs.Nodup := by
    refine nodup_flatMap K.1 _ hA_nd ?_ ?_
    · intro a _
      exact nodup_map_of_inj K.2 _ hB_nd (fun _ _ _ _ h => by injection h)
    · intro a _ a' _ hne p hp hp'
      rw [List.mem_map] at hp hp'
      rcases hp with ⟨b, _, rfl⟩
      rcases hp' with ⟨b', _, heq⟩
      injection heq with ha _
      exact hne ha.symm
  have hpairs_len : pairs.length = n * n := by
    have haux : ∀ (l : List Nat), (l.flatMap (fun a => K.2.map (fun b => (a, b)))).length = l.length * K.2.length := by
      intro l
      induction l with
      | nil => simp
      | cons _ xs ih => simp [List.flatMap_cons, List.length_append, ih, Nat.succ_mul, Nat.add_comm]
    rw [haux K.1, hA_len, hB_len]
  have hf_mem : ∀ p ∈ pairs, mkEdge p.1 p.2 ∈ H.edges.filter (edgeInCopyB K) := by
    intro p hp
    simp only [pairs, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨a, ha, b, hb, rfl⟩
    simp only [List.mem_filter]
    refine ⟨hadj a ha b hb, ?_⟩
    unfold edgeInCopyB mkEdge
    split <;> simp [ha, hb]
  have hf_inj : ∀ p ∈ pairs, ∀ q ∈ pairs, mkEdge p.1 p.2 = mkEdge q.1 q.2 -> p = q := by
    intro p hp q hq heq
    simp only [pairs, List.mem_flatMap, List.mem_map] at hp hq
    rcases hp with ⟨a, ha, b, hb, rfl⟩
    rcases hq with ⟨c, hc, d, hd, rfl⟩
    rcases mkEdge_eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hd (hdisj a ha)
  have hle : pairs.length <= (H.edges.filter (edgeInCopyB K)).length :=
    length_le_of_inj pairs (H.edges.filter (edgeInCopyB K)) (fun p => mkEdge p.1 p.2)
      hpairs_nd hf_mem hf_inj
  have hge : (H.edges.filter (edgeInCopyB K)).length <= pairs.length := by
    have := length_le_of_nodup_subset (H.edges.filter (edgeInCopyB K))
      (pairs.map (fun p => mkEdge p.1 p.2)) (nodup_filter _ H.nodup) ?_
    · simpa using this
    · intro e he
      simp only [List.mem_filter] at he
      rcases he with ⟨he_mem, he_in⟩
      have hv := H.valid e he_mem
      simp only [edgeInCopyB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he_in
      rcases he_in with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine List.mem_map.mpr ⟨(e.1, e.2), ?_, mkEdge_eq_of_lt hv.1⟩
        simp only [pairs, List.mem_flatMap, List.mem_map]
        exact ⟨e.1, h1, e.2, h2, rfl⟩
      · refine List.mem_map.mpr ⟨(e.2, e.1), ?_, ?_⟩
        · simp only [pairs, List.mem_flatMap, List.mem_map]
          exact ⟨e.2, h2, e.1, h1, rfl⟩
        · rw [mkEdge_symm]
          exact mkEdge_eq_of_lt hv.1
  exact Nat.le_antisymm (by rw [<- hpairs_len]; exact hge) (by rw [<- hpairs_len]; exact hle)

/-- First-moment counting bound: if `H` is Ramsey for `K_{n,n}` (`n >= 1`), then
    `C_{n,n}(H) >= 2^(n^2 - 1)`. -/
theorem first_moment_lower_bound {v n : Nat} (H : SimpleGraph v) (hn : 1 <= n)
    (hR : IsRamsey H n) :
    2 ^ (n * n - 1) <= C_nn H n := by
  let copies := allKnnCopies H n
  let m := H.edges.length
  let rel : List Bool -> List Nat × List Nat -> Bool :=
    fun bs K => isMonoOnMask (H.edges.map (edgeInCopyB K)) bs
  have hnn_pos : 1 <= n * n := Nat.mul_pos hn hn
  have hlow : ∀ bs ∈ allBools m, 1 <= (copies.filter (fun K => rel bs K)).length := by
    intro bs hbs
    have hlen : bs.length = m := mem_allBools_iff.mp hbs
    rcases hR (colorFromBools H.edges bs) with ⟨K, hK, ⟨target, hmono⟩⟩
    have hmask : allSameOnMask target (H.edges.map (edgeInCopyB K)) bs = true := by
      apply allSameOnMask_of_colorFromBools target H.edges bs (edgeInCopyB K) H.nodup hlen
      intro e he hpe
      simp only [edgeInCopyB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpe
      have hv := H.valid e he
      rcases hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := hmono e.1 h1 e.2 h2
        rwa [mkEdge_eq_of_lt hv.1] at this
      · have := hmono e.2 h2 e.1 h1
        rw [mkEdge_symm, mkEdge_eq_of_lt hv.1] at this
        exact this
    have hrel : rel bs K = true := by
      simp only [rel, isMonoOnMask, Bool.or_eq_true]
      cases target with
      | false => exact Or.inr hmask
      | true => exact Or.inl hmask
    have hmem : K ∈ copies.filter (fun K => rel bs K) := List.mem_filter.mpr ⟨hK, hrel⟩
    exact List.length_pos_of_mem hmem
  have h1 : 2 ^ m <= sumList (allBools m) (fun bs => (copies.filter (fun K => rel bs K)).length) := by
    have := mul_le_sumList (allBools m) (fun bs => (copies.filter (fun K => rel bs K)).length) 1 hlow
    simpa [length_allBools] using this
  have hswap : sumList (allBools m) (fun bs => (copies.filter (fun K => rel bs K)).length) =
               sumList copies (fun K => ((allBools m).filter (fun bs => rel bs K)).length) :=
    sumList_swap (allBools m) copies rel
  have h2 : 2 ^ m * 2 ^ (n * n - 1) <=
      sumList copies (fun K => ((allBools m).filter (fun bs => rel bs K)).length * 2 ^ (n * n - 1)) := by
    rw [sumList_mul_right]
    exact Nat.mul_le_mul_right (2 ^ (n * n - 1)) (hswap ▸ h1)
  have hterm : ∀ K ∈ copies,
      ((allBools m).filter (fun bs => rel bs K)).length * 2 ^ (n * n - 1) = 2 ^ m := by
    intro K hK
    have hct : countTrue (H.edges.map (edgeInCopyB K)) = n * n := by
      rw [countTrue_map]
      exact copy_edge_count H K hK
    have hmlen : (H.edges.map (edgeInCopyB K)).length = m := by simp [m]
    have hres := count_isMonoOnMask_mul (H.edges.map (edgeInCopyB K)) (by omega)
    simpa [rel, hct, hmlen] using hres
  have hsum_eq :
      sumList copies (fun K => ((allBools m).filter (fun bs => rel bs K)).length * 2 ^ (n * n - 1)) =
      copies.length * 2 ^ m := by
    rw [<- sumList_const copies (2 ^ m)]
    exact Nat.le_antisymm
      (sumList_le_sumList copies (fun K hK => Nat.le_of_eq (hterm K hK)))
      (sumList_le_sumList copies (fun K hK => Nat.le_of_eq (hterm K hK).symm))
  have hfinal : 2 ^ (n * n - 1) * 2 ^ m <= copies.length * 2 ^ m := by
    rw [Nat.mul_comm (2 ^ (n * n - 1)) (2 ^ m)]
    exact hsum_eq ▸ h2
  exact Nat.le_of_mul_le_mul_right hfinal (Nat.pow_pos (by decide : 0 < 2))

/-! ### Section 7: Matching-incidence upper bound (`C_nn H n * fact n <= choose m n * 2^(n-1)`) -/

def isMatching : List Edge -> Bool
  | [] => true
  | e :: es =>
    es.all (fun e' =>
      decide (e.1 ≠ e'.1) && decide (e.1 ≠ e'.2) &&
      decide (e.2 ≠ e'.1) && decide (e.2 ≠ e'.2)) &&
    isMatching es

def matchingInCopyB (M : List Edge) (K : List Nat × List Nat) : Bool :=
  isMatching M && M.all (edgeInCopyB K)

def matchingVerts : List Edge -> List Nat
  | [] => []
  | e :: es => e.1 :: e.2 :: matchingVerts es

theorem length_matchingVerts (M : List Edge) : (matchingVerts M).length = 2 * M.length := by
  induction M with
  | nil => simp [matchingVerts]
  | cons e es ih =>
    simp [matchingVerts, ih]
    omega

theorem mem_matchingVerts_iff (M : List Edge) (x : Nat) :
    x ∈ matchingVerts M ↔ ∃ e ∈ M, x = e.1 ∨ x = e.2 := by
  induction M with
  | nil => simp [matchingVerts]
  | cons e es ih =>
    simp only [matchingVerts, List.mem_cons, ih]
    constructor
    · rintro (rfl | rfl | ⟨e', he', hx⟩)
      · exact ⟨e, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨e, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨e', Or.inr he', hx⟩
    · rintro ⟨e', he'm, hx⟩
      rcases he'm with rfl | he'
      · rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨e', he', hx⟩)

theorem nodup_matchingVerts (M : List Edge) (hm : isMatching M = true)
    (hne : ∀ e ∈ M, e.1 ≠ e.2) :
    (matchingVerts M).Nodup := by
  induction M with
  | nil => simp [matchingVerts]
  | cons e es ih =>
    simp only [isMatching, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hm
    simp only [matchingVerts, List.nodup_cons]
    refine ⟨?_, ?_, ih hm.2 (fun e' he' => hne e' (List.mem_cons_of_mem e he'))⟩
    · intro h1
      simp only [List.mem_cons, mem_matchingVerts_iff] at h1
      rcases h1 with heq | ⟨e', he', hx⟩
      · exact hne e List.mem_cons_self heq
      · have hdisj := hm.1 e' he'
        rcases hx with heq | heq
        · exact hdisj.1.1.1 heq
        · exact hdisj.1.1.2 heq
    · intro h2
      rw [mem_matchingVerts_iff] at h2
      rcases h2 with ⟨e', he', hx⟩
      have hdisj := hm.1 e' he'
      rcases hx with heq | heq
      · exact hdisj.1.2 heq
      · exact hdisj.2 heq

/-- Build the raw bipartition from a base edge `e0`, remaining edges `rest`, and orientation bits `bs`. -/
def orientRest : List Edge -> List Bool -> List Nat × List Nat
  | e :: es, b :: bs =>
    let p := orientRest es bs
    if b then (e.1 :: p.1, e.2 :: p.2) else (e.2 :: p.1, e.1 :: p.2)
  | _, _ => ([], [])

def canonPair (p : List Nat × List Nat) : List Nat × List Nat :=
  let s1 := sortNat p.1
  let s2 := sortNat p.2
  match s1, s2 with
  | a :: _, b :: _ => if a < b then (s1, s2) else (s2, s1)
  | _, _ => (s1, s2)

def canonFromMatching (e0 : Edge) (rest : List Edge) (bs : List Bool) : List Nat × List Nat :=
  let p := orientRest rest bs
  canonPair (e0.1 :: p.1, e0.2 :: p.2)

theorem orientRest_mem_iff (rest : List Edge) (bs : List Bool) (S1 S2 : List Nat)
    (hlen : bs.length = rest.length)
    (hcross : ∀ e ∈ rest, (e.1 ∈ S1 ∧ e.2 ∈ S2) ∨ (e.1 ∈ S2 ∧ e.2 ∈ S1))
    (hmatch : ∀ e ∈ rest, ∀ b, b = decide (e.1 ∈ S1) -> True) :
    ∃ bs' ∈ allBools rest.length,
      (∀ x, x ∈ (orientRest rest bs').1 ↔ ∃ e ∈ rest, (e.1 ∈ S1 ∧ x = e.1) ∨ (e.1 ∉ S1 ∧ x = e.2)) ∧
      (∀ x, x ∈ (orientRest rest bs').2 ↔ ∃ e ∈ rest, (e.1 ∈ S1 ∧ x = e.2) ∨ (e.1 ∉ S1 ∧ x = e.1)) := by
  induction rest generalizing bs with
  | nil =>
    exact ⟨[], by simp [allBools], by simp [orientRest], by simp [orientRest]⟩
  | cons e es ih =>
    cases bs with
    | nil => cases hlen
    | cons b bs0 =>
      have ⟨bs', hbs', h1, h2⟩ := ih bs0 (Nat.succ.inj hlen)
        (fun e' he' => hcross e' (List.mem_cons_of_mem e he'))
        (fun _ _ _ _ => trivial)
      let bit := decide (e.1 ∈ S1)
      refine ⟨bit :: bs', ?_, ?_, ?_⟩
      · exact mem_allBools_iff.mpr (by simp [mem_allBools_iff.mp hbs'])
      · intro x
        simp only [orientRest]
        by_cases he1 : e.1 ∈ S1
        · have hbit : bit = true := by simp [bit, he1]
          simp only [hbit, ↓reduceIte, List.mem_cons, h1 x]
          constructor
          · rintro (rfl | ⟨e', he', hx⟩)
            · exact ⟨e, Or.inl rfl, Or.inl ⟨he1, rfl⟩⟩
            · exact ⟨e', Or.inr he', hx⟩
          · rintro ⟨e', he'm, hx⟩
            rcases he'm with rfl | he'
            · rcases hx with ⟨_, rfl⟩ | ⟨hnot, _⟩
              · exact Or.inl rfl
              · exact absurd he1 hnot
            · exact Or.inr ⟨e', he', hx⟩
        · have hbit : bit = false := by simp [bit, he1]
          simp only [hbit, Bool.false_eq_true, ↓reduceIte, List.mem_cons, h1 x]
          constructor
          · rintro (rfl | ⟨e', he', hx⟩)
            · exact ⟨e, Or.inl rfl, Or.inr ⟨he1, rfl⟩⟩
            · exact ⟨e', Or.inr he', hx⟩
          · rintro ⟨e', he'm, hx⟩
            rcases he'm with rfl | he'
            · rcases hx with ⟨hyes, _⟩ | ⟨_, rfl⟩
              · exact absurd hyes he1
              · exact Or.inl rfl
            · exact Or.inr ⟨e', he', hx⟩
      · intro x
        simp only [orientRest]
        by_cases he1 : e.1 ∈ S1
        · have hbit : bit = true := by simp [bit, he1]
          simp only [hbit, ↓reduceIte, List.mem_cons, h2 x]
          constructor
          · rintro (rfl | ⟨e', he', hx⟩)
            · exact ⟨e, Or.inl rfl, Or.inl ⟨he1, rfl⟩⟩
            · exact ⟨e', Or.inr he', hx⟩
          · rintro ⟨e', he'm, hx⟩
            rcases he'm with rfl | he'
            · rcases hx with ⟨_, rfl⟩ | ⟨hnot, _⟩
              · exact Or.inl rfl
              · exact absurd he1 hnot
            · exact Or.inr ⟨e', he', hx⟩
        · have hbit : bit = false := by simp [bit, he1]
          simp only [hbit, Bool.false_eq_true, ↓reduceIte, List.mem_cons, h2 x]
          constructor
          · rintro (rfl | ⟨e', he', hx⟩)
            · exact ⟨e, Or.inl rfl, Or.inr ⟨he1, rfl⟩⟩
            · exact ⟨e', Or.inr he', hx⟩
          · rintro ⟨e', he'm, hx⟩
            rcases he'm with rfl | he'
            · rcases hx with ⟨hyes, _⟩ | ⟨_, rfl⟩
              · exact absurd hyes he1
              · exact Or.inl rfl
            · exact Or.inr ⟨e', he', hx⟩

/-- Each `n`-edge matching `M` (for `n >= 1`) is contained in at most `2^(n - 1)` copies of `K_{n,n}`. -/
theorem copies_containing_matching_le {v n : Nat} (H : SimpleGraph v) (hn : 1 <= n)
    (M : List Edge) (hM : M ∈ sublistsOfLen n H.edges) :
    ((allKnnCopies H n).filter (fun K => matchingInCopyB M K)).length <= 2 ^ (n - 1) := by
  by_cases hmatch : isMatching M = true
  · have hMlen : M.length = n := mem_sublistsOfLen_length hM
    have hMsub : M.Sublist H.edges := mem_sublistsOfLen_sublist hM
    cases M with
    | nil =>
      simp at hMlen
      omega
    | cons e0 rest =>
      have hrest_len : rest.length = n - 1 := by
        simp only [List.length_cons] at hMlen
        omega
      rw [<- length_allBools (n - 1)]
      apply length_le_of_surj (allBools (n - 1))
        ((allKnnCopies H n).filter (fun K => matchingInCopyB (e0 :: rest) K))
        (canonFromMatching e0 rest)
      · exact nodup_filter _ (nodup_allKnnCopies H n)
      · intro K hK
        simp only [List.mem_filter, matchingInCopyB, Bool.and_eq_true, List.all_eq_true] at hK
        rcases hK with ⟨hK_mem, _, hM_in⟩
        have ⟨hA_len, hB_len, hA_inc, hB_inc, _, _, hdisj, _, hhead⟩ := mem_allKnnCopies_props hK_mem
        have hverts_nd : (matchingVerts (e0 :: rest)).Nodup :=
          nodup_matchingVerts (e0 :: rest) hmatch (fun e he =>
            Nat.ne_of_lt (H.valid e (hMsub.subset he)).1)
        have hverts_len : (matchingVerts (e0 :: rest)).length = (K.1 ++ K.2).length := by
          rw [length_matchingVerts, hMlen, List.length_append, hA_len, hB_len]
          omega
        have hAB_nd : (K.1 ++ K.2).Nodup := by
          rw [List.nodup_append]
          exact ⟨strictlyInc_nodup hA_inc, strictlyInc_nodup hB_inc,
                 fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
        have hverts_sub : ∀ x ∈ matchingVerts (e0 :: rest), x ∈ K.1 ++ K.2 := by
          intro x hx
          rcases (mem_matchingVerts_iff (e0 :: rest) x).mp hx with ⟨e, he, hxe⟩
          have hin := hM_in e he
          simp only [edgeInCopyB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hin
          rw [List.mem_append]
          rcases hxe with rfl | rfl <;> rcases hin with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl h1
          · exact Or.inr h1
          · exact Or.inr h2
          · exact Or.inl h2
        have hAB_eq_verts : ∀ x, x ∈ K.1 ++ K.2 -> x ∈ matchingVerts (e0 :: rest) := by
          intro x hx
          exact Classical.byContradiction (fun hnot => by
            have hsub' : ∀ y ∈ matchingVerts (e0 :: rest), y ∈ (K.1 ++ K.2).erase x := by
              intro y hy
              refine (List.mem_erase_of_ne ?_).mpr (hverts_sub y hy)
              intro heq
              exact hnot (heq ▸ hy)
            have hle := length_le_of_nodup_subset (matchingVerts (e0 :: rest))
              ((K.1 ++ K.2).erase x) hverts_nd hsub'
            have hpos : 0 < (K.1 ++ K.2).length := List.length_pos_of_mem hx
            have he := List.length_erase_of_mem hx
            omega)
        have hcross_AB : ∀ e ∈ e0 :: rest,
            (e.1 ∈ K.1 ∧ e.2 ∈ K.2) ∨ (e.1 ∈ K.2 ∧ e.2 ∈ K.1) := by
          intro e he
          have hin := hM_in e he
          simpa [edgeInCopyB] using hin
        have hcross_BA : ∀ e ∈ e0 :: rest,
            (e.1 ∈ K.2 ∧ e.2 ∈ K.1) ∨ (e.1 ∈ K.1 ∧ e.2 ∈ K.2) := by
          intro e he
          exact (hcross_AB e he).symm
        have he0_cross := hcross_AB e0 List.mem_cons_self
        have hcover : ∀ (S1 S2 : List Nat),
            (∀ x, x ∈ S1 ∨ x ∈ S2 ↔ x ∈ K.1 ∨ x ∈ K.2) ->
            (∀ a ∈ S1, a ∉ S2) ->
            e0.1 ∈ S1 -> e0.2 ∈ S2 ->
            (∀ e ∈ rest, (e.1 ∈ S1 ∧ e.2 ∈ S2) ∨ (e.1 ∈ S2 ∧ e.2 ∈ S1)) ->
            ∃ bs' ∈ allBools (n - 1),
              (∀ x, x ∈ (e0.1 :: (orientRest rest bs').1) ↔ x ∈ S1) ∧
              (∀ x, x ∈ (e0.2 :: (orientRest rest bs').2) ↔ x ∈ S2) := by
          intro S1 S2 hU hD he01 he02 hcr
          have dummy := orientRest_mem_iff rest (List.replicate rest.length false) S1 S2
            (List.length_replicate) hcr (fun _ _ _ _ => trivial)
          rcases dummy with ⟨bs', hbs', h1, h2⟩
          refine ⟨bs', hrest_len ▸ hbs', ?_, ?_⟩
          · intro x
            simp only [List.mem_cons, h1 x]
            constructor
            · rintro (rfl | ⟨e', he', ⟨he'1, rfl⟩ | ⟨he'1, rfl⟩⟩)
              · exact he01
              · exact he'1
              · rcases hcr e' he' with ⟨hy, _⟩ | ⟨_, hy⟩
                · exact absurd hy he'1
                · exact hy
            · intro hx1
              have hxAB : x ∈ K.1 ++ K.2 := List.mem_append.mpr ((hU x).mp (Or.inl hx1))
              have hxv := hAB_eq_verts x hxAB
              rcases (mem_matchingVerts_iff (e0 :: rest) x).mp hxv with ⟨e', he'm, hxe'⟩
              simp only [List.mem_cons] at he'm
              rcases he'm with rfl | he'
              · rcases hxe' with rfl | rfl
                · exact Or.inl rfl
                · exact absurd hx1 (fun h => hD e'.2 h he02)
              · rcases hxe' with rfl | rfl
                · rcases hcr e' he' with ⟨he'1, _⟩ | ⟨he'1, _⟩
                  · exact Or.inr ⟨e', he', Or.inl ⟨he'1, rfl⟩⟩
                  · exact absurd he'1 (hD e'.1 hx1)
                · rcases hcr e' he' with ⟨_, he'2⟩ | ⟨_, he'2⟩
                  · exact absurd he'2 (hD e'.2 hx1)
                  · exact Or.inr ⟨e', he', Or.inr ⟨fun h => by
                      rcases hcr e' he' with ⟨_, hy⟩ | ⟨hy, _⟩
                      · exact absurd hy (hD e'.2 hx1)
                      · exact absurd hy (hD e'.1 h), rfl⟩⟩
          · intro x
            simp only [List.mem_cons, h2 x]
            constructor
            · rintro (rfl | ⟨e', he', ⟨he'1, rfl⟩ | ⟨he'1, rfl⟩⟩)
              · exact he02
              · rcases hcr e' he' with ⟨_, hy⟩ | ⟨hy, _⟩
                · exact hy
                · exact absurd hy (fun h => hD e'.1 he'1 h)
              · rcases hcr e' he' with ⟨hy, _⟩ | ⟨hy, _⟩
                · exact absurd hy he'1
                · exact hy
            · intro hx2
              have hxAB : x ∈ K.1 ++ K.2 := List.mem_append.mpr ((hU x).mp (Or.inr hx2))
              have hxv := hAB_eq_verts x hxAB
              rcases (mem_matchingVerts_iff (e0 :: rest) x).mp hxv with ⟨e', he'm, hxe'⟩
              simp only [List.mem_cons] at he'm
              rcases he'm with rfl | he'
              · rcases hxe' with rfl | rfl
                · exact absurd hx2 (hD e'.1 he01)
                · exact Or.inl rfl
              · rcases hxe' with rfl | rfl
                · rcases hcr e' he' with ⟨he'1, _⟩ | ⟨_, _⟩
                  · exact absurd hx2 (hD e'.1 he'1)
                  · exact Or.inr ⟨e', he', Or.inr ⟨fun h => hD e'.1 h hx2, rfl⟩⟩
                · rcases hcr e' he' with ⟨he'1, _⟩ | ⟨_, he'2⟩
                  · exact Or.inr ⟨e', he', Or.inl ⟨he'1, rfl⟩⟩
                  · exact absurd hx2 (hD e'.2 he'2)
        cases hK1 : K.1 with
        | nil => simp [hK1] at hA_len; omega
        | cons a0 as0 =>
          cases hK2 : K.2 with
          | nil => simp [hK2] at hB_len; omega
          | cons b0 bs0 =>
            have ha0_lt_b0 : a0 < b0 := by simpa [hK1, hK2] using hhead
            rcases he0_cross with ⟨he01, he02⟩ | ⟨he01, he02⟩
            · rcases hcover K.1 K.2 (fun _ => Iff.rfl) hdisj he01 he02
                (fun e he => hcross_AB e (List.mem_cons_of_mem e0 he)) with ⟨bs', hbs', hS1, hS2⟩
              refine ⟨bs', hbs', ?_⟩
              have hs1_eq : sortNat (e0.1 :: (orientRest rest bs').1) = K.1 :=
                eq_of_strictlyInc_mem_iff (strictlyInc_sortNat _) hA_inc
                  (fun x => by rw [mem_sortNat_iff, hS1 x])
              have hs2_eq : sortNat (e0.2 :: (orientRest rest bs').2) = K.2 :=
                eq_of_strictlyInc_mem_iff (strictlyInc_sortNat _) hB_inc
                  (fun x => by rw [mem_sortNat_iff, hS2 x])
              simp only [canonFromMatching, canonPair, hs1_eq, hs2_eq, hK1, hK2, ha0_lt_b0, ↓reduceIte]
              rw [<- hK1, <- hK2]
            · rcases hcover K.2 K.1 (fun x => Or.comm)
                (fun b hb ha => hdisj b ha hb) he01 he02
                (fun e he => hcross_BA e (List.mem_cons_of_mem e0 he)) with ⟨bs', hbs', hS1, hS2⟩
              refine ⟨bs', hbs', ?_⟩
              have hs1_eq : sortNat (e0.1 :: (orientRest rest bs').1) = K.2 :=
                eq_of_strictlyInc_mem_iff (strictlyInc_sortNat _) hB_inc
                  (fun x => by rw [mem_sortNat_iff, hS1 x])
              have hs2_eq : sortNat (e0.2 :: (orientRest rest bs').2) = K.1 :=
                eq_of_strictlyInc_mem_iff (strictlyInc_sortNat _) hA_inc
                  (fun x => by rw [mem_sortNat_iff, hS2 x])
              have hnot : ¬ b0 < a0 := by omega
              simp only [canonFromMatching, canonPair, hs1_eq, hs2_eq, hK1, hK2, hnot, ↓reduceIte]
              rw [<- hK1, <- hK2]
  · have hzero : (allKnnCopies H n).filter (fun K => matchingInCopyB M K) = [] := by
      simp [matchingInCopyB, hmatch]
    simp [hzero]

theorem isMatching_of_zip {A p : List Nat} (hA : A.Nodup) (hp : p.Nodup)
    (hdisj : ∀ a ∈ A, a ∉ p) (hlen : A.length = p.length) :
    isMatching ((A.zip p).map (fun q => mkEdge q.1 q.2)) = true := by
  induction A generalizing p with
  | nil => simp [isMatching]
  | cons a as ih =>
    cases p with
    | nil => cases hlen
    | cons b bs =>
      have ha := List.nodup_cons.mp hA
      have hb := List.nodup_cons.mp hp
      have hlen' : as.length = bs.length := Nat.succ.inj hlen
      simp only [List.zip_cons_cons, List.map_cons, isMatching, Bool.and_eq_true,
                 List.all_eq_true, decide_eq_true_eq]
      refine ⟨?_, ih ha.2 hb.2 (fun x hx hxb => hdisj x (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem b hxb)) hlen'⟩
      intro e' he'
      rw [List.mem_map] at he'
      rcases he' with ⟨⟨c, d⟩, hcd, rfl⟩
      have hc : c ∈ as := (List.of_mem_zip hcd).1
      have hd : d ∈ bs := (List.of_mem_zip hcd).2
      have hac : a ≠ c := fun h => ha.1 (h ▸ hc)
      have had : a ≠ d := fun h => hdisj a List.mem_cons_self (List.mem_cons_of_mem b (h ▸ hd))
      have hbc : b ≠ c := fun h => hdisj c (List.mem_cons_of_mem a hc) (h ▸ List.mem_cons_self)
      have hbd : b ≠ d := fun h => hb.1 (h ▸ hd)
      unfold mkEdge
      split <;> split <;> exact ⟨⟨⟨by assumption, by assumption⟩, by assumption⟩, by assumption⟩

/-- Each `K_{n,n}` copy `K` contains at least `n!` distinct `n`-edge matchings in `H`. -/
theorem matchings_in_copy_ge {v n : Nat} (H : SimpleGraph v)
    (K : List Nat × List Nat) (hK : K ∈ allKnnCopies H n) :
    fact n <= ((sublistsOfLen n H.edges).filter (fun M => matchingInCopyB M K)).length := by
  have ⟨hA_len, hB_len, hA_inc, hB_inc, _, _, hdisj, hadj, _⟩ := mem_allKnnCopies_props hK
  have hA_nd : K.1.Nodup := strictlyInc_nodup hA_inc
  have hB_nd : K.2.Nodup := strictlyInc_nodup hB_inc
  let mkRaw : List Nat -> List Edge := fun p => (K.1.zip p).map (fun q => mkEdge q.1 q.2)
  let mkM : List Nat -> List Edge := fun p => H.edges.filter (fun e => decide (e ∈ mkRaw p))
  rw [show fact n = (perms K.2).length by rw [length_perms, hB_len]]
  apply length_le_of_inj (perms K.2)
    ((sublistsOfLen n H.edges).filter (fun M => matchingInCopyB M K)) mkM
  · exact nodup_perms K.2 hB_nd
  · intro p hp
    have ⟨hp_len, hp_nd, hp_mem⟩ := mem_perms_props hB_nd hp
    have hzip_len : K.1.length = p.length := by rw [hA_len, hp_len, hB_len]
    have hraw_len : (mkRaw p).length = n := by
      simp only [mkRaw, List.length_map, List.length_zip, hzip_len, Nat.min_self, hp_len, hB_len]
    have hraw_sub : ∀ e ∈ mkRaw p, e ∈ H.edges := by
      intro e he
      rw [List.mem_map] at he
      rcases he with ⟨⟨a, b⟩, hab, rfl⟩
      have ha : a ∈ K.1 := (List.of_mem_zip hab).1
      have hb : b ∈ K.2 := (hp_mem b).mp (List.of_mem_zip hab).2
      exact hadj a ha b hb
    have hraw_match : isMatching (mkRaw p) = true :=
      isMatching_of_zip hA_nd hp_nd (fun a ha hap => hdisj a ha ((hp_mem a).mp hap)) hzip_len
    have hraw_nd : (mkRaw p).Nodup := by
      have hzip_nd : ∀ (A q : List Nat), A.Nodup -> (A.zip q).Nodup := by
        intro A q hndA
        induction A generalizing q with
        | nil => simp
        | cons a as ih =>
          cases q with
          | nil => simp
          | cons b bs =>
            have ha := List.nodup_cons.mp hndA
            simp only [List.zip_cons_cons, List.nodup_cons]
            exact ⟨fun hm => ha.1 (List.of_mem_zip hm).1, ih bs ha.2⟩
      apply nodup_map_of_inj (K.1.zip p) (fun q => mkEdge q.1 q.2) (hzip_nd K.1 p hA_nd)
      · intro q1 hq1 q2 hq2 heq
        rcases q1 with ⟨a1, b1⟩
        rcases q2 with ⟨a2, b2⟩
        have ha1 := (List.of_mem_zip hq1).1
        have hb1 := (hp_mem b1).mp (List.of_mem_zip hq1).2
        have ha2 := (List.of_mem_zip hq2).1
        have hb2 := (hp_mem b2).mp (List.of_mem_zip hq2).2
        rcases mkEdge_eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd hb2 (hdisj a1 ha1)
    have hm_len : (mkM p).length = n := by
      have heq_len := length_eq_of_nodup_iff (mkM p) (mkRaw p)
        (nodup_filter _ H.nodup) hraw_nd
        (fun e => by
          simp only [mkM, List.mem_filter, decide_eq_true_eq]
          exact ⟨fun h => h.2, fun h => ⟨hraw_sub e h, h⟩⟩)
      exact heq_len.trans hraw_len
    have hm_mem_sub : mkM p ∈ sublistsOfLen n H.edges := by
      rw [<- hm_len]
      exact mem_sublistsOfLen_of_sublist List.filter_sublist
    have hm_in_K : (mkM p).all (edgeInCopyB K) = true := by
      simp only [List.all_eq_true]
      intro e he
      have hr : e ∈ mkRaw p := by simpa [mkM] using (List.mem_filter.mp he).2
      rw [List.mem_map] at hr
      rcases hr with ⟨⟨a, b⟩, hab, rfl⟩
      have ha : a ∈ K.1 := (List.of_mem_zip hab).1
      have hb : b ∈ K.2 := (hp_mem b).mp (List.of_mem_zip hab).2
      unfold edgeInCopyB mkEdge
      split <;> simp [ha, hb]
    have hm_match : isMatching (mkM p) = true := by
      have hsub_match : ∀ (l1 l2 : List Edge), l1.Nodup -> (∀ e ∈ l1, e ∈ l2) ->
          isMatching l2 = true -> isMatching l1 = true := by
        intro l1 l2 hnd1 hsub hml2
        have hpair_disj : ∀ e1 ∈ l2, ∀ e2 ∈ l2, e1 ≠ e2 ->
            e1.1 ≠ e2.1 ∧ e1.1 ≠ e2.2 ∧ e1.2 ≠ e2.1 ∧ e1.2 ≠ e2.2 := by
          clear hnd1 hsub
          induction l2 with
          | nil => intro _ h; cases h
          | cons e es ih =>
            simp only [isMatching, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hml2
            intro e1 h1 e2 h2 hne
            simp only [List.mem_cons] at h1 h2
            rcases h1 with rfl | h1' <;> rcases h2 with rfl | h2'
            · exact absurd rfl hne
            · have ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hml2.1 e2 h2'
              exact ⟨h1, h2, h3, h4⟩
            · have ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hml2.1 e1 h1'
              exact ⟨h1.symm, h3.symm, h2.symm, h4.symm⟩
            · exact ih hml2.2 e1 h1' e2 h2' hne
        induction l1 with
        | nil => simp [isMatching]
        | cons e es ih =>
          have he := List.nodup_cons.mp hnd1
          simp only [isMatching, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
          refine ⟨?_, ih he.2 (fun e' he' => hsub e' (List.mem_cons_of_mem e he'))⟩
          intro e' he'
          have hne : e ≠ e' := fun h => he.1 (h ▸ he')
          have ⟨h1, h2, h3, h4⟩ := hpair_disj e (hsub e List.mem_cons_self) e' (hsub e' (List.mem_cons_of_mem e he')) hne
          exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact hsub_match (mkM p) (mkRaw p) (nodup_filter _ H.nodup)
        (fun e he => by simpa [mkM] using (List.mem_filter.mp he).2) hraw_match
    exact List.mem_filter.mpr ⟨hm_mem_sub, by simp [matchingInCopyB, hm_match, hm_in_K]⟩
  · intro p1 hp1 p2 hp2 heq
    have ⟨hp1_len, _, hp1_mem⟩ := mem_perms_props hB_nd hp1
    have ⟨hp2_len, _, hp2_mem⟩ := mem_perms_props hB_nd hp2
    have hraw_eq : ∀ e, e ∈ mkRaw p1 ↔ e ∈ mkRaw p2 := by
      intro e
      have h1 : e ∈ mkM p1 ↔ e ∈ mkRaw p1 := by
        simp only [mkM, List.mem_filter, decide_eq_true_eq]
        refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        rw [List.mem_map] at h
        rcases h with ⟨⟨a, b⟩, hab, rfl⟩
        exact hadj a (List.of_mem_zip hab).1 b ((hp1_mem b).mp (List.of_mem_zip hab).2)
      have h2 : e ∈ mkM p2 ↔ e ∈ mkRaw p2 := by
        simp only [mkM, List.mem_filter, decide_eq_true_eq]
        refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        rw [List.mem_map] at h
        rcases h with ⟨⟨a, b⟩, hab, rfl⟩
        exact hadj a (List.of_mem_zip hab).1 b ((hp2_mem b).mp (List.of_mem_zip hab).2)
      rw [<- h1, heq, h2]
    have hzip_eq : ∀ (A q1 q2 : List Nat), A.Nodup ->
        (∀ a ∈ A, a ∉ q1) -> (∀ a ∈ A, a ∉ q2) ->
        A.length = q1.length -> A.length = q2.length ->
        (∀ e, e ∈ (A.zip q1).map (fun q => mkEdge q.1 q.2) ↔
              e ∈ (A.zip q2).map (fun q => mkEdge q.1 q.2)) ->
        q1 = q2 := by
      intro A q1 q2 hndA hD1 hD2 hl1 hl2 hiff
      induction A generalizing q1 q2 with
      | nil =>
        have h1 : q1 = [] := List.eq_nil_of_length_eq_zero hl1.symm
        have h2 : q2 = [] := List.eq_nil_of_length_eq_zero hl2.symm
        rw [h1, h2]
      | cons a as ih =>
        cases q1 with
        | nil => cases hl1
        | cons b1 bs1 =>
          cases q2 with
          | nil => cases hl2
          | cons b2 bs2 =>
            have ha := List.nodup_cons.mp hndA
            have he_in1 : mkEdge a b1 ∈ ((a :: as).zip (b1 :: bs1)).map (fun q => mkEdge q.1 q.2) :=
              List.mem_map.mpr ⟨(a, b1), List.mem_cons_self, rfl⟩
            have he_in2 : mkEdge a b1 ∈ ((a :: as).zip (b2 :: bs2)).map (fun q => mkEdge q.1 q.2) :=
              (hiff _).mp he_in1
            have hb_eq : b1 = b2 := by
              rw [List.mem_map] at he_in2
              rcases he_in2 with ⟨⟨c, d⟩, hcd, hme⟩
              simp only [List.zip_cons_cons, List.mem_cons] at hcd
              rcases hcd with ⟨rfl, rfl⟩ | hcd'
              · rcases mkEdge_eq_iff.mp hme with ⟨_, rfl⟩ | ⟨rfl, _⟩
                · rfl
                · exact absurd List.mem_cons_self (hD1 a List.mem_cons_self)
              · have hc : c ∈ as := (List.of_mem_zip hcd').1
                have hd : d ∈ bs2 := (List.of_mem_zip hcd').2
                rcases mkEdge_eq_iff.mp hme with ⟨rfl, _⟩ | ⟨_, hda⟩
                · exact absurd hc ha.1
                · exact absurd (hda ▸ List.mem_cons_of_mem b2 hd) (hD2 a List.mem_cons_self)
            subst hb_eq
            have hiff' : ∀ e, e ∈ (as.zip bs1).map (fun q => mkEdge q.1 q.2) ↔
                              e ∈ (as.zip bs2).map (fun q => mkEdge q.1 q.2) := by
              intro e
              have he := hiff e
              simp only [List.zip_cons_cons, List.map_cons, List.mem_cons] at he
              constructor
              · intro h1
                rcases he.mp (Or.inr h1) with rfl | h2
                · exfalso
                  rw [List.mem_map] at h1
                  rcases h1 with ⟨⟨c, d⟩, hcd, hme⟩
                  have hc : c ∈ as := (List.of_mem_zip hcd).1
                  rcases mkEdge_eq_iff.mp hme with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact ha.1 hc
                  · exact hD2 c (List.mem_cons_of_mem a hc) List.mem_cons_self
                · exact h2
              · intro h2
                rcases he.mpr (Or.inr h2) with rfl | h1
                · exfalso
                  rw [List.mem_map] at h2
                  rcases h2 with ⟨⟨c, d⟩, hcd, hme⟩
                  have hc : c ∈ as := (List.of_mem_zip hcd).1
                  rcases mkEdge_eq_iff.mp hme with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact ha.1 hc
                  · exact hD1 c (List.mem_cons_of_mem a hc) List.mem_cons_self
                · exact h1
            exact congrArg (b1 :: ·) (ih bs1 bs2 ha.2
              (fun x hx hxb => hD1 x (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem b1 hxb))
              (fun x hx hxb => hD2 x (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem b1 hxb))
              (Nat.succ.inj hl1) (Nat.succ.inj hl2) hiff')
    exact hzip_eq K.1 p1 p2 hA_nd
      (fun a ha hap => hdisj a ha ((hp1_mem a).mp hap))
      (fun a ha hap => hdisj a ha ((hp2_mem a).mp hap))
      (by rw [hA_len, hp1_len, hB_len])
      (by rw [hA_len, hp2_len, hB_len])
      hraw_eq

/-- Matching-incidence upper bound:
    `C_{n,n}(H) * n! <= choose m n * 2^(n - 1)` for every simple graph `H` and all `n >= 1`. -/
theorem matching_incidence_upper_bound {v n : Nat} (H : SimpleGraph v) (hn : 1 <= n) :
    C_nn H n * fact n <= choose H.edgeCount n * 2 ^ (n - 1) := by
  let copies := allKnnCopies H n
  let subs := sublistsOfLen n H.edges
  let rel : List Nat × List Nat -> List Edge -> Bool := fun K M => matchingInCopyB M K
  have h1 : copies.length * fact n <=
      sumList copies (fun K => (subs.filter (fun M => rel K M)).length) :=
    mul_le_sumList copies _ (fact n) (fun K hK => matchings_in_copy_ge H K hK)
  have hswap : sumList copies (fun K => (subs.filter (fun M => rel K M)).length) =
      sumList subs (fun M => (copies.filter (fun K => rel K M)).length) :=
    sumList_swap copies subs rel
  have h2 : sumList subs (fun M => (copies.filter (fun K => rel K M)).length) <=
      subs.length * 2 ^ (n - 1) :=
    sumList_le_mul subs _ (2 ^ (n - 1)) (fun M hM => copies_containing_matching_le H hn M hM)
  have hsub_len : subs.length = choose H.edgeCount n := length_sublistsOfLen n H.edges
  exact Nat.le_trans h1 (hswap ▸ hsub_len ▸ h2)

/-- Combined copy-count upper bound:
    `C_{n,n}(H) * (n!)^2 <= 2^(n - 1) * m^n` for every simple graph `H` and all `n >= 1`. -/
theorem copy_count_upper_bound {v n : Nat} (H : SimpleGraph v) (hn : 1 <= n) :
    C_nn H n * (fact n) ^ 2 <= 2 ^ (n - 1) * H.edgeCount ^ n := by
  have h1 := matching_incidence_upper_bound H hn
  have h2 : choose H.edgeCount n * fact n <= H.edgeCount ^ n :=
    choose_mul_fact_le_pow H.edgeCount n
  calc
    C_nn H n * (fact n) ^ 2
        = (C_nn H n * fact n) * fact n := by
          rw [Nat.pow_two, Nat.mul_assoc]
    _ <= (choose H.edgeCount n * 2 ^ (n - 1)) * fact n :=
          Nat.mul_le_mul_right (fact n) h1
    _ = 2 ^ (n - 1) * (choose H.edgeCount n * fact n) := by
          rw [Nat.mul_right_comm, Nat.mul_comm]
    _ <= 2 ^ (n - 1) * H.edgeCount ^ n :=
          Nat.mul_le_mul_left (2 ^ (n - 1)) h2

/-! ### Section 8: Main Erdős #560 lower bound theorems (all `n >= 1`) -/

/-- Main theorem: for all `n >= 1` and every finite simple graph `H` with `m = H.edgeCount`
    edges that is Ramsey for `K_{n,n}`,
    `2^(n^2 - 1) * (n!)^2 <= 2^(n - 1) * m^n`. -/
theorem erdos560_ramsey_lower_bound {v n : Nat} (H : SimpleGraph v) (hn : 1 <= n)
    (hR : IsRamsey H n) :
    2 ^ (n * n - 1) * (fact n) ^ 2 <= 2 ^ (n - 1) * H.edgeCount ^ n :=
  Nat.le_trans
    (Nat.mul_le_mul_right ((fact n) ^ 2) (first_moment_lower_bound H hn hR))
    (copy_count_upper_bound H hn)

/-- Reduced integer-power form (matching `Erdos560.lean`):
    `2^(n * (n - 1)) * (n!)^2 <= m^n` for all `n >= 1`. -/
theorem erdos560_ramsey_lower_bound_reduced {v n : Nat} (H : SimpleGraph v) (hn : 1 <= n)
    (hR : IsRamsey H n) :
    2 ^ (n * (n - 1)) * (fact n) ^ 2 <= H.edgeCount ^ n := by
  have h := erdos560_ramsey_lower_bound H hn hR
  have hexp : n * n - 1 = (n - 1) + n * (n - 1) := by
    have hmul : n * (n - 1) + n = n * n := by
      calc
        n * (n - 1) + n = n * (n - 1) + n * 1 := by simp
        _ = n * (n - 1 + 1) := by rw [<- Nat.mul_add]
        _ = n * n := by rw [Nat.sub_add_cancel hn]
    omega
  rw [hexp, Nat.pow_add, Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide : 0 < 2))

/-- Size Ramsey formulation: if there exists any finite simple graph with `m` edges
    that is Ramsey for `K_{n,n}` (`n >= 1`), then `2^(n * (n - 1)) * (n!)^2 <= m^n`. -/
theorem hat_R_lower_bound {n m : Nat} (hn : 1 <= n)
    (hex : ∃ (v : Nat) (H : SimpleGraph v), H.edgeCount = m ∧ IsRamsey H n) :
    2 ^ (n * (n - 1)) * (fact n) ^ 2 <= m ^ n := by
  rcases hex with ⟨_, H, hm, hR⟩
  rw [<- hm]
  exact erdos560_ramsey_lower_bound_reduced H hn hR

end Erdos560Full

/-! ### Axiom audit -/

#print axioms Erdos560Full.first_moment_lower_bound
#print axioms Erdos560Full.matching_incidence_upper_bound
#print axioms Erdos560Full.copy_count_upper_bound
#print axioms Erdos560Full.erdos560_ramsey_lower_bound
#print axioms Erdos560Full.erdos560_ramsey_lower_bound_reduced
#print axioms Erdos560Full.hat_R_lower_bound
