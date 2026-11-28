/-
Paper §`sec:bridge`–§`sec:corr`: the counting layer of the upper bound.

* `pathCount_add_choose` — the reflection identity for nonnegative lattice
  paths (paper Lemma `lem:counts`, the proof of `eq:ballot` and `eq:bridgecount`).
* `ballot_reflection`, `ballot_closed` — the ballot numbers `B_q(h)`.
* `bridge_reflection` — the bridge counts `G_N(h,k)`.

Everything here is finite combinatorics: a lattice path is a `List Bool`
(`true` = up-step), and the nonnegativity constraint is the Bool-valued
recursive predicate `nonNegFrom`.
-/
import Dyckcert.LowerBound.StationaryTail
namespace DyckCert

open Finset

namespace Bridge

/-! ## The path model -/

/-- `nonNegFrom h l` says: the walk that starts at height `h` and reads the
steps of `l` (`true` = up, `false` = down) never goes below `0`. -/
def nonNegFrom : ℕ → List Bool → Bool
  | _, [] => true
  | h, (true :: t) => nonNegFrom (h + 1) t
  | 0, (false :: _) => false
  | (h + 1), (false :: t) => nonNegFrom h t

@[simp] lemma nonNegFrom_nil (h : ℕ) : nonNegFrom h [] = true := rfl

@[simp] lemma nonNegFrom_true (h : ℕ) (t : List Bool) :
    nonNegFrom h (true :: t) = nonNegFrom (h + 1) t := rfl

@[simp] lemma nonNegFrom_false_zero (t : List Bool) :
    nonNegFrom 0 (false :: t) = false := rfl

@[simp] lemma nonNegFrom_false_succ (h : ℕ) (t : List Bool) :
    nonNegFrom (h + 1) (false :: t) = nonNegFrom h t := rfl

/-- All `Bool`-lists of a given length, as a `Finset`. -/
def allLists : ℕ → Finset (List Bool)
  | 0 => {[]}
  | (L + 1) => ((allLists L).image (List.cons true)) ∪
      ((allLists L).image (List.cons false))

lemma mem_allLists : ∀ (L : ℕ) (l : List Bool), l ∈ allLists L ↔ l.length = L
  | 0, l => by
      constructor
      · intro h; simp [allLists] at h; simp [h]
      · intro h
        have : l = [] := List.eq_nil_of_length_eq_zero h
        simp [allLists, this]
  | (L + 1), l => by
      constructor
      · intro hmem
        simp only [allLists, Finset.mem_union, Finset.mem_image] at hmem
        rcases hmem with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;>
          simp [(mem_allLists L t).mp ht]
      · intro hlen
        match l with
        | [] => simp at hlen
        | (c :: t) =>
          have ht : t.length = L := by simpa using hlen
          simp only [allLists, Finset.mem_union, Finset.mem_image]
          cases c
          · exact Or.inr ⟨t, (mem_allLists L t).mpr ht, rfl⟩
          · exact Or.inl ⟨t, (mem_allLists L t).mpr ht, rfl⟩

/-- The set of nonnegative lattice paths that start at height `h`, use `a`
up-steps and `b` down-steps (and hence end at height `h + a - b`). -/
def pathSet (a b h : ℕ) : Finset (List Bool) :=
  (allLists (a + b)).filter
    (fun l => l.count true = a ∧ nonNegFrom h l = true)

/-- The number of such paths. -/
def pathCount (a b h : ℕ) : ℕ := (pathSet a b h).card

lemma mem_pathSet {a b h : ℕ} {l : List Bool} :
    l ∈ pathSet a b h ↔
      l.length = a + b ∧ l.count true = a ∧ nonNegFrom h l = true := by
  simp only [pathSet, Finset.mem_filter, mem_allLists, and_assoc]

@[simp] lemma count_true_cons_true (t : List Bool) :
    (true :: t).count true = t.count true + 1 := by simp [List.count_cons]

@[simp] lemma count_true_cons_false (t : List Bool) :
    (false :: t).count true = t.count true := by simp [List.count_cons]

/-! ## Splitting off the first step -/

lemma mem_pathSet_cons_true {a b h : ℕ} {t : List Bool} :
    (true :: t) ∈ pathSet (a + 1) b h ↔ t ∈ pathSet a b (h + 1) := by
  simp only [mem_pathSet, nonNegFrom_true, List.length_cons, count_true_cons_true]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩

lemma not_mem_pathSet_cons_true_zero {b h : ℕ} {t : List Bool} :
    (true :: t) ∉ pathSet 0 b h := by
  simp only [mem_pathSet, count_true_cons_true, not_and]
  intro _ h2; omega

lemma mem_pathSet_cons_false {a b h : ℕ} {t : List Bool} :
    (false :: t) ∈ pathSet a (b + 1) (h + 1) ↔ t ∈ pathSet a b h := by
  simp only [mem_pathSet, nonNegFrom_false_succ, List.length_cons,
    count_true_cons_false]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩

lemma not_mem_pathSet_cons_false_hzero {a b : ℕ} {t : List Bool} :
    (false :: t) ∉ pathSet a b 0 := by
  simp only [mem_pathSet, nonNegFrom_false_zero, not_and]
  intro _ _; simp

lemma not_mem_pathSet_cons_false_bzero {a h : ℕ} {t : List Bool} :
    (false :: t) ∉ pathSet a 0 h := by
  simp only [mem_pathSet, count_true_cons_false, List.length_cons, not_and]
  intro h1 h2
  have := t.count_le_length (a := true)
  omega

private lemma mem_image_cons {c : Bool} {S : Finset (List Bool)} {l : List Bool} :
    l ∈ S.image (List.cons c) ↔ ∃ t ∈ S, l = c :: t := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩

private lemma nil_not_mem_image_cons {c : Bool} {S : Finset (List Bool)} :
    ([] : List Bool) ∉ S.image (List.cons c) := by
  rw [mem_image_cons]; rintro ⟨t, -, h⟩; exact absurd h (by simp)

private lemma nil_not_mem_pathSet {a b h : ℕ} (hab : a + b ≠ 0) :
    ([] : List Bool) ∉ pathSet a b h := by
  rw [mem_pathSet]
  rintro ⟨h1, -, -⟩
  rw [List.length_nil] at h1
  omega

private lemma cons_ne_mem_image {c d : Bool} (hcd : c ≠ d) {S : Finset (List Bool)}
    {t : List Bool} : (c :: t) ∉ S.image (List.cons d) := by
  rw [mem_image_cons]; rintro ⟨u, -, h⟩; rw [List.cons.injEq] at h; exact hcd h.1

private lemma image_cons_iff {c : Bool} {S : Finset (List Bool)} {t : List Bool} :
    (c :: t) ∈ S.image (List.cons c) ↔ t ∈ S := by
  rw [mem_image_cons]
  constructor
  · rintro ⟨u, hu, heq⟩; rw [List.cons.injEq] at heq; rw [heq.2]; exact hu
  · intro ht; exact ⟨t, ht, rfl⟩

/-! ### The six recursion steps -/

lemma pathSet_zero_zero (h : ℕ) : pathSet 0 0 h = {([] : List Bool)} := by
  ext l
  rcases l with _ | ⟨c, t⟩
  · simp [mem_pathSet]
  · rw [Finset.mem_singleton]
    constructor
    · intro hm
      have h1 := (mem_pathSet.mp hm).1
      simp only [List.length_cons] at h1
      omega
    · intro h; exact absurd h (by simp)

lemma pathSet_up_bzero (a h : ℕ) :
    pathSet (a + 1) 0 h = (pathSet a 0 (h + 1)).image (List.cons true) := by
  ext l
  rcases l with _ | ⟨c, t⟩
  · simp [nil_not_mem_pathSet (by omega : a + 1 + 0 ≠ 0), nil_not_mem_image_cons]
  · cases c
    · simp [not_mem_pathSet_cons_false_bzero,
        cons_ne_mem_image (by simp : (false : Bool) ≠ true)]
    · rw [mem_pathSet_cons_true, image_cons_iff]

lemma pathSet_up_hzero (a b : ℕ) :
    pathSet (a + 1) b 0 = (pathSet a b 1).image (List.cons true) := by
  ext l
  rcases l with _ | ⟨c, t⟩
  · simp [nil_not_mem_pathSet (by omega : a + 1 + b ≠ 0), nil_not_mem_image_cons]
  · cases c
    · simp [not_mem_pathSet_cons_false_hzero,
        cons_ne_mem_image (by simp : (false : Bool) ≠ true)]
    · rw [mem_pathSet_cons_true, image_cons_iff]

lemma pathSet_down_azero_hzero (b : ℕ) : pathSet 0 (b + 1) 0 = ∅ := by
  ext l
  rcases l with _ | ⟨c, t⟩
  · simp [nil_not_mem_pathSet (by omega : 0 + (b + 1) ≠ 0)]
  · cases c
    · simp [not_mem_pathSet_cons_false_hzero]
    · simp [not_mem_pathSet_cons_true_zero]

lemma pathSet_down_azero (b h : ℕ) :
    pathSet 0 (b + 1) (h + 1) = (pathSet 0 b h).image (List.cons false) := by
  ext l
  rcases l with _ | ⟨c, t⟩
  · simp [nil_not_mem_pathSet (by omega : 0 + (b + 1) ≠ 0), nil_not_mem_image_cons]
  · cases c
    · rw [mem_pathSet_cons_false, image_cons_iff]
    · simp [not_mem_pathSet_cons_true_zero,
        cons_ne_mem_image (by simp : (true : Bool) ≠ false)]

lemma pathSet_split (a b h : ℕ) :
    pathSet (a + 1) (b + 1) (h + 1)
      = (pathSet a (b + 1) (h + 2)).image (List.cons true) ∪
        (pathSet (a + 1) b h).image (List.cons false) := by
  ext l
  rcases l with _ | ⟨c, t⟩
  · simp [nil_not_mem_pathSet (by omega : a + 1 + (b + 1) ≠ 0),
      nil_not_mem_image_cons]
  · cases c
    · rw [mem_pathSet_cons_false, Finset.mem_union, image_cons_iff]
      simp [cons_ne_mem_image (by simp : (false : Bool) ≠ true)]
    · rw [mem_pathSet_cons_true, Finset.mem_union, image_cons_iff]
      simp [cons_ne_mem_image (by simp : (true : Bool) ≠ false)]

private lemma cons_inj (c : Bool) : Function.Injective (List.cons c) := by
  intro x y hxy; rw [List.cons.injEq] at hxy; exact hxy.2

private lemma card_image_cons (c : Bool) (S : Finset (List Bool)) :
    (S.image (List.cons c)).card = S.card :=
  Finset.card_image_of_injective _ (cons_inj c)

private lemma disj_images (S T : Finset (List Bool)) :
    Disjoint (S.image (List.cons true)) (T.image (List.cons false)) := by
  rw [Finset.disjoint_left]
  intro l hl
  rw [mem_image_cons] at hl
  obtain ⟨u, -, rfl⟩ := hl
  exact cons_ne_mem_image (by simp : (true : Bool) ≠ false)

@[simp] lemma pathCount_zero_zero (h : ℕ) : pathCount 0 0 h = 1 := by
  rw [pathCount, pathSet_zero_zero, Finset.card_singleton]

lemma pathCount_up_bzero (a h : ℕ) : pathCount (a + 1) 0 h = pathCount a 0 (h + 1) := by
  rw [pathCount, pathCount, pathSet_up_bzero, card_image_cons]

lemma pathCount_up_hzero (a b : ℕ) : pathCount (a + 1) b 0 = pathCount a b 1 := by
  rw [pathCount, pathCount, pathSet_up_hzero, card_image_cons]

@[simp] lemma pathCount_down_azero_hzero (b : ℕ) : pathCount 0 (b + 1) 0 = 0 := by
  rw [pathCount, pathSet_down_azero_hzero, Finset.card_empty]

lemma pathCount_down_azero (b h : ℕ) :
    pathCount 0 (b + 1) (h + 1) = pathCount 0 b h := by
  rw [pathCount, pathCount, pathSet_down_azero, card_image_cons]

/-- Splitting on the first step: the fundamental recursion. -/
lemma pathCount_split (a b h : ℕ) :
    pathCount (a + 1) (b + 1) (h + 1)
      = pathCount a (b + 1) (h + 2) + pathCount (a + 1) b h := by
  rw [pathCount, pathCount, pathCount, pathSet_split,
    Finset.card_union_of_disjoint (disj_images _ _), card_image_cons, card_image_cons]

/-- With no down-steps there is exactly one path. -/
lemma pathCount_bzero (a : ℕ) : ∀ h : ℕ, pathCount a 0 h = 1 := by
  induction a with
  | zero => intro h; exact pathCount_zero_zero h
  | succ a ih => intro h; rw [pathCount_up_bzero]; exact ih (h + 1)

/-- With no up-steps and enough initial height there is exactly one path. -/
lemma pathCount_azero : ∀ (b h : ℕ), b ≤ h → pathCount 0 b h = 1 := by
  intro b
  induction b with
  | zero => intro h _; exact pathCount_zero_zero h
  | succ b ih =>
    intro h hb
    match h with
    | 0 => omega
    | (h + 1) => rw [pathCount_down_azero]; exact ih h (by omega)

/-! ## The reflection identity -/

private theorem aux : ∀ (L a b h : ℕ), a + b ≤ L → b ≤ a + h →
    pathCount a b h + (a + b).choose (a + h + 1) = (a + b).choose a := by
  intro L
  induction L with
  | zero =>
    intro a b h hL hab
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    have h1 : pathCount 0 0 h = 1 := pathCount_zero_zero h
    have h2 : (0 + 0).choose (0 + h + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h3 : (0 + 0).choose 0 = 1 := Nat.choose_zero_right _
    omega
  | succ L ih =>
    intro a b h hL hab
    match a, b with
    | 0, 0 =>
      have h1 : pathCount 0 0 h = 1 := pathCount_zero_zero h
      have h2 : (0 + 0).choose (0 + h + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h3 : (0 + 0).choose 0 = 1 := Nat.choose_zero_right _
      omega
    | 0, (B + 1) =>
      have h1 : pathCount 0 (B + 1) h = 1 := pathCount_azero (B + 1) h (by omega)
      have h2 : (0 + (B + 1)).choose (0 + h + 1) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      have h3 : (0 + (B + 1)).choose 0 = 1 := Nat.choose_zero_right _
      omega
    | (A + 1), 0 =>
      have h1 : pathCount (A + 1) 0 h = 1 := pathCount_bzero (A + 1) h
      have h2 : (A + 1 + 0).choose (A + 1 + h + 1) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      have h3 : (A + 1 + 0).choose (A + 1) = 1 := by
        rw [Nat.add_zero]; exact Nat.choose_self _
      omega
    | (A + 1), (B + 1) =>
      match h with
      | 0 =>
        have hs : pathCount (A + 1) (B + 1) 0 = pathCount A (B + 1) 1 :=
          pathCount_up_hzero A (B + 1)
        have IH := ih A (B + 1) 1 (by omega) (by omega)
        have e1 : A + (B + 1) = A + B + 1 := by omega
        have e2 : A + 1 + 1 = A + 1 + 1 := rfl
        rw [e1] at IH
        have g1 : A + 1 + (B + 1) = (A + B + 1) + 1 := by omega
        have g2 : A + 1 + 0 + 1 = (A + 1) + 1 := by omega
        rw [g1, g2, hs, Nat.choose_succ_succ' (A + B + 1) (A + 1),
          Nat.choose_succ_succ' (A + B + 1) A]
        omega
      | (H + 1) =>
        have hs := pathCount_split A B H
        have IH1 := ih A (B + 1) (H + 2) (by omega) (by omega)
        have IH2 := ih (A + 1) B H (by omega) (by omega)
        have e1 : A + (B + 1) = A + B + 1 := by omega
        have e2 : A + (H + 2) + 1 = (A + H + 2) + 1 := by omega
        have e3 : A + 1 + B = A + B + 1 := by omega
        have e4 : A + 1 + H + 1 = A + H + 2 := by omega
        rw [e1, e2] at IH1
        rw [e3, e4] at IH2
        have g1 : A + 1 + (B + 1) = (A + B + 1) + 1 := by omega
        have g2 : A + 1 + (H + 1) + 1 = (A + H + 2) + 1 := by omega
        rw [g1, g2, hs, Nat.choose_succ_succ' (A + B + 1) (A + H + 2),
          Nat.choose_succ_succ' (A + B + 1) A]
        omega

/-- **Reflection identity** (paper Lemma `lem:counts`).  The number of nonnegative
lattice paths starting at height `h` with `a` up-steps and `b` down-steps
satisfies `pathCount a b h = C(a+b, a) - C(a+b, a+h+1)`, stated additively
so as to avoid truncated subtraction.  The hypothesis `b ≤ a + h` says the
path ends at a nonnegative height. -/
theorem pathCount_add_choose (a b h : ℕ) (hab : b ≤ a + h) :
    pathCount a b h + (a + b).choose (a + h + 1) = (a + b).choose a :=
  aux (a + b) a b h le_rfl hab

/-! ## Ballot numbers and bridge counts -/

/-- The ballot number `B_q(h)`: the number of nonnegative lattice paths with
`q` up-steps and `q + h` down-steps running from height `h` to height `0`. -/
def ballot (q h : ℕ) : ℕ := pathCount q (q + h) h

/-- The bridge count `G_N(h,k)`: the number of nonnegative lattice paths with
`N + k` up-steps and `N + h` down-steps running from height `h` to height `k`. -/
def bridge (N h k : ℕ) : ℕ := pathCount (N + k) (N + h) h

/-- **Ballot numbers, reflection form** (paper eq. `eq:ballot`, via its proof):
`B_q(h) = C(2q+h, q) - C(2q+h, q+h+1)`. -/
theorem ballot_reflection (q h : ℕ) :
    ballot q h + (2 * q + h).choose (q + h + 1) = (2 * q + h).choose q := by
  have e : q + (q + h) = 2 * q + h := by ring
  have := pathCount_add_choose q (q + h) h le_rfl
  rwa [e] at this

/-- **Bridge counts, reflection form** (paper eq. `eq:bridgecount`):
`G_N(h,k) = C(2N+h+k, N+k) - C(2N+h+k, N+h+k+1)`. -/
theorem bridge_reflection (N h k : ℕ) :
    bridge N h k + (2 * N + h + k).choose (N + h + k + 1)
      = (2 * N + h + k).choose (N + k) := by
  have e1 : N + k + (N + h) = 2 * N + h + k := by ring
  have e2 : N + k + h + 1 = N + h + k + 1 := by ring
  have := pathCount_add_choose (N + k) (N + h) h (by omega)
  rwa [e1, e2] at this

/-- The ballot number is the bridge count with right endpoint `0`. -/
lemma ballot_eq_bridge (q h : ℕ) : ballot q h = bridge q h 0 := by
  simp [ballot, bridge]

private lemma cancel_helper {B C0 C1 q h : ℕ}
    (hrefl : B + C0 = C1) (hstep : C1 * (q + 1) = C0 * (q + 1 + h + 1)) :
    (q + 1 + h + 1) * B = (h + 1) * C1 := by
  have e1 : (q + 1 + h + 1) * B + (q + 1 + h + 1) * C0 = (q + 1 + h + 1) * C1 := by
    rw [← Nat.mul_add, hrefl]
  have e2 : (q + 1 + h + 1) * C0 = C1 * (q + 1) := by
    rw [Nat.mul_comm]; exact hstep.symm
  have e3 : (q + 1 + h + 1) * C1 = (h + 1) * C1 + C1 * (q + 1) := by ring
  rw [e2, e3] at e1
  exact Nat.add_right_cancel e1

/-- **Ballot numbers, closed form** (paper eq. `eq:ballot`):
`(q+h+1) · B_q(h) = (h+1) · C(2q+h, q)`, i.e.
`B_q(h) = ((h+1)/(q+h+1)) · C(2q+h, q)`. -/
theorem ballot_closed (q h : ℕ) :
    (q + h + 1) * ballot q h = (h + 1) * ((2 * q + h).choose q) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have h1 : ballot 0 h = 1 := by
      rw [ballot, Nat.zero_add]; exact pathCount_azero h h le_rfl
    have h2 : (2 * 0 + h).choose 0 = 1 := Nat.choose_zero_right _
    rw [h1, h2]; omega
  · obtain ⟨Q, rfl⟩ : ∃ Q, q = Q + 1 := ⟨q - 1, by omega⟩
    have hLQ : 2 * (Q + 1) + h - Q = Q + 1 + h + 1 := by omega
    have hsymm : (2 * (Q + 1) + h).choose (Q + 1 + h + 1)
        = (2 * (Q + 1) + h).choose Q := by
      rw [← hLQ]; exact Nat.choose_symm (by omega)
    have hstep : (2 * (Q + 1) + h).choose (Q + 1) * (Q + 1)
        = (2 * (Q + 1) + h).choose Q * (Q + 1 + h + 1) := by
      rw [← hLQ]; exact Nat.choose_succ_right_eq _ Q
    have hrefl := ballot_reflection (Q + 1) h
    rw [hsymm] at hrefl
    exact cancel_helper hrefl hstep

/-! ### Numerical sanity checks (kernel-decided) -/

set_option maxRecDepth 40000 in
/-- `B_3(0) = catalan 3 = 5`. -/
example : ballot 3 0 = 5 := by decide

set_option maxRecDepth 40000 in
/-- `G_1(1,1) = C(4,2) - C(4,4) = 5`. -/
example : bridge 1 1 1 = 5 := by decide

set_option maxRecDepth 40000 in
/-- `pathCount 4 4 0 = catalan 4 = 14`. -/
example : pathCount 4 4 0 = 14 := by decide

/-! ## The nonnegativity constraint as a statement about prefix heights -/

/-- `nonNegFrom h l` holds exactly when every prefix of `l` has at least
`(length − h)/2` up-steps, i.e. every partial height is `≥ 0`. -/
lemma nonNegFrom_iff (l : List Bool) : ∀ h : ℕ,
    (nonNegFrom h l = true ↔
      ∀ k : ℕ, (l.take k).length ≤ h + 2 * (l.take k).count true) := by
  induction l with
  | nil => intro h; simp
  | cons c t ih =>
    intro h
    cases c
    · match h with
      | 0 =>
        constructor
        · intro hcon; exact absurd hcon (by simp)
        · intro hall
          have h1 := hall 1
          simp only [List.take_succ_cons, List.take_zero, List.length_cons,
            List.length_nil, count_true_cons_false, List.count_nil] at h1
          omega
      | (H + 1) =>
        rw [nonNegFrom_false_succ, ih H]
        constructor
        · intro hall k
          match k with
          | 0 => simp
          | (j + 1) =>
            have hj := hall j
            simp only [List.take_succ_cons, List.length_cons, count_true_cons_false]
            omega
        · intro hall j
          have hj := hall (j + 1)
          simp only [List.take_succ_cons, List.length_cons,
            count_true_cons_false] at hj
          omega
    · rw [nonNegFrom_true, ih (h + 1)]
      constructor
      · intro hall k
        match k with
        | 0 => simp
        | (j + 1) =>
          have hj := hall j
          simp only [List.take_succ_cons, List.length_cons, count_true_cons_true]
          omega
      · intro hall j
        have hj := hall (j + 1)
        simp only [List.take_succ_cons, List.length_cons,
          count_true_cons_true] at hj
        omega

/-! ## Transfer to the concrete chain `DyckWordN` -/

private lemma count_eq_sum_map_bool (l : List Bool) (s : Bool) :
    l.count s = (l.map fun x => if x = s then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.count_cons, List.map_cons, List.sum_cons, ih]
    by_cases h : a = s <;> simp [h] <;> omega

lemma count_true_add_count_false (l : List Bool) :
    l.count true + l.count false = l.length := by
  induction l with
  | nil => simp
  | cons a t ih => cases a <;> simp [List.count_cons] <;> omega

/-- Prefix counts of `List.ofFn` as filter cardinalities (`Bool` version of
`DyckCert.count_take_ofFn`). -/
lemma count_take_ofFn_bool {m : ℕ} (g : Fin m → Bool) (s : Bool) (k : ℕ) :
    ((List.ofFn g).take k).count s
      = (univ.filter fun j : Fin m => (j : ℕ) < k ∧ g j = s).card := by
  rw [count_eq_sum_map_bool, List.map_take, List.map_ofFn, List.sum_take_ofFn,
    Finset.card_filter, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by
    by_cases h1 : (j : ℕ) < k <;> by_cases h2 : g j = s <;>
      simp [h1, h2, Function.comp]

/-- The `Skeleton` height function, read off the list of steps. -/
lemma height_eq_counts (n : ℕ) (w : Fin (2 * n) → Bool) (k : ℕ) :
    height n w k
      = (((List.ofFn w).take k).count true : ℤ)
        - (((List.ofFn w).take k).count false : ℤ) := by
  simp only [height, count_take_ofFn_bool]

/-- A word of `Fin (2n) → Bool` is Dyck exactly when its list of steps is a
nonnegative path from height `0` with `n` up-steps. -/
lemma isDyck_iff (n : ℕ) (w : Fin (2 * n) → Bool) :
    IsDyck n w ↔
      ((List.ofFn w).count true = n ∧ nonNegFrom 0 (List.ofFn w) = true) := by
  have hlen : (List.ofFn w).length = 2 * n := List.length_ofFn
  have hsum : ∀ k, ((List.ofFn w).take k).count true
      + ((List.ofFn w).take k).count false = min k (2 * n) := by
    intro k
    rw [count_true_add_count_false, List.length_take, hlen]
  have hfull : (List.ofFn w).take (2 * n) = List.ofFn w :=
    List.take_of_length_le (by omega)
  have hs2 := hsum (2 * n)
  rw [hfull, min_self] at hs2
  rw [nonNegFrom_iff]
  constructor
  · rintro ⟨hnn, hzero⟩
    have h0 := hzero
    rw [height_eq_counts, hfull] at h0
    refine ⟨by omega, ?_⟩
    intro k
    rcases le_or_gt k (2 * n) with hk | hk
    · have h1 := hnn k hk
      rw [height_eq_counts] at h1
      have hs := hsum k
      rw [List.length_take, hlen]
      omega
    · have hk' : (List.ofFn w).take k = List.ofFn w :=
        List.take_of_length_le (by omega)
      rw [hk']
      omega
  · rintro ⟨hc, hp⟩
    refine ⟨?_, ?_⟩
    · intro k hk
      have h1 := hp k
      rw [List.length_take, hlen] at h1
      have hs := hsum k
      rw [height_eq_counts]
      omega
    · rw [height_eq_counts, hfull]
      omega

private lemma ofFn_get_cast {l : List Bool} {m : ℕ} (hcast : m = l.length) :
    List.ofFn (fun i : Fin m => l.get (Fin.cast hcast i)) = l := by
  apply List.ext_getElem
  · rw [List.length_ofFn]; exact hcast
  · intro i h1 h2
    rw [List.getElem_ofFn]
    simp [List.get_eq_getElem]

/-- **The state space is the set of nonnegative paths from `0` to `0`.** -/
theorem card_dyckWordN_eq_pathCount (n : ℕ) :
    Fintype.card (DyckWordN n) = pathCount n n 0 := by
  rw [pathCount, ← Finset.card_univ]
  apply Finset.card_bij (fun (x : DyckWordN n) _ => List.ofFn x.1)
  · intro x _
    rw [mem_pathSet]
    have h := (isDyck_iff n x.1).mp x.2
    exact ⟨by rw [List.length_ofFn]; omega, h.1, h.2⟩
  · intro x _ y _ hxy
    exact Subtype.ext (List.ofFn_injective hxy)
  · intro l hl
    rw [mem_pathSet] at hl
    have hcast : 2 * n = l.length := by omega
    have hofFn : List.ofFn (fun i : Fin (2 * n) => l.get (Fin.cast hcast i)) = l :=
      ofFn_get_cast hcast
    have hdyck : IsDyck n (fun i : Fin (2 * n) => l.get (Fin.cast hcast i)) := by
      rw [isDyck_iff, hofFn]
      exact ⟨hl.2.1, hl.2.2⟩
    exact ⟨⟨_, hdyck⟩, Finset.mem_univ _, hofFn⟩

/-- `pathCount n n 0 = catalan n`. -/
theorem pathCount_self_eq_catalan (n : ℕ) : pathCount n n 0 = catalan n := by
  have h1 : (n + 0 + 1) * ballot n 0 = (0 + 1) * ((2 * n + 0).choose n) :=
    ballot_closed n 0
  simp only [ballot, Nat.add_zero, Nat.zero_add, Nat.one_mul] at h1
  have hcb : Nat.centralBinom n = (2 * n).choose n := rfl
  have h4 : (n + 1) * catalan n = (2 * n).choose n := by
    rw [← hcb]; exact succ_mul_catalan_eq_centralBinom n
  exact Nat.eq_of_mul_eq_mul_left (by omega) (h1.trans h4.symm)

/-- **The number of Dyck words of semilength `n` is `catalan n`.**  (This
upgrades `catalan_le_card_dyckWordN` of `StationaryTail.lean` to an equality.) -/
theorem card_dyckWordN (n : ℕ) : Fintype.card (DyckWordN n) = catalan n := by
  rw [card_dyckWordN_eq_pathCount, pathCount_self_eq_catalan]

/-! ## Concatenation: prefix, bridge, suffix -/

/-- The height reached by `l` when started at height `h` (clamped at `0`; the
clamping never occurs under `nonNegFrom h l`). -/
def endHeight : ℕ → List Bool → ℕ
  | h, [] => h
  | h, (true :: t) => endHeight (h + 1) t
  | 0, (false :: t) => endHeight 0 t
  | (h + 1), (false :: t) => endHeight h t

@[simp] lemma endHeight_nil (h : ℕ) : endHeight h [] = h := rfl

@[simp] lemma endHeight_true (h : ℕ) (t : List Bool) :
    endHeight h (true :: t) = endHeight (h + 1) t := rfl

@[simp] lemma endHeight_false_succ (h : ℕ) (t : List Bool) :
    endHeight (h + 1) (false :: t) = endHeight h t := rfl

@[simp] lemma count_false_cons_false (t : List Bool) :
    (false :: t).count false = t.count false + 1 := by simp [List.count_cons]

@[simp] lemma count_false_cons_true (t : List Bool) :
    (true :: t).count false = t.count false := by simp [List.count_cons]

/-- Under nonnegativity, `endHeight h x = h + #up(x) − #down(x)`. -/
lemma endHeight_add_count (x : List Bool) : ∀ h : ℕ, nonNegFrom h x = true →
    endHeight h x + x.count false = h + x.count true := by
  induction x with
  | nil => intro h _; simp
  | cons c t ih =>
    intro h hx
    cases c
    · match h with
      | 0 => exact absurd hx (by simp)
      | (H + 1) =>
        rw [nonNegFrom_false_succ] at hx
        have h2 := ih H hx
        simp only [endHeight_false_succ, count_true_cons_false,
          count_false_cons_false]
        omega
    · rw [nonNegFrom_true] at hx
      have h2 := ih (h + 1) hx
      simp only [endHeight_true, count_true_cons_true, count_false_cons_true]
      omega

/-- Nonnegativity of a concatenation splits at the junction. -/
lemma nonNegFrom_append (x z : List Bool) : ∀ h : ℕ,
    (nonNegFrom h (x ++ z) = true ↔
      (nonNegFrom h x = true ∧ nonNegFrom (endHeight h x) z = true)) := by
  induction x with
  | nil => intro h; simp
  | cons c t ih =>
    intro h
    cases c
    · match h with
      | 0 => simp
      | (H + 1) =>
        rw [List.cons_append, nonNegFrom_false_succ, ih H, nonNegFrom_false_succ,
          endHeight_false_succ]
    · rw [List.cons_append, nonNegFrom_true, ih (h + 1), nonNegFrom_true,
        endHeight_true]

/-- **The fibre over a fixed prefix.**  Fixing an initial segment `x` of a
nonnegative path leaves exactly the nonnegative completions starting at the
height `x` reaches. -/
lemma pathSet_prefix (x : List Bool) (h a b : ℕ) (hx : nonNegFrom h x = true) :
    (pathSet (x.count true + a) (x.count false + b) h).filter
        (fun l => l.take x.length = x)
      = (pathSet a b (endHeight h x)).image (fun z => x ++ z) := by
  have hxlen : x.length = x.count true + x.count false :=
    (count_true_add_count_false x).symm
  ext l
  simp only [Finset.mem_filter, Finset.mem_image, mem_pathSet]
  constructor
  · rintro ⟨⟨hlen, hcnt, hnn⟩, htake⟩
    have hcat := List.take_append_drop x.length l
    rw [htake] at hcat
    have hdl := congrArg List.length hcat
    rw [List.length_append] at hdl
    have hc2 := congrArg (fun u : List Bool => u.count true) hcat
    simp only [List.count_append] at hc2
    have hnn2 : nonNegFrom h (x ++ l.drop x.length) = true := by rw [hcat]; exact hnn
    rw [nonNegFrom_append] at hnn2
    exact ⟨l.drop x.length, ⟨by omega, by omega, hnn2.2⟩, hcat⟩
  · rintro ⟨z, ⟨hzl, hzc, hzn⟩, rfl⟩
    refine ⟨⟨?_, ?_, ?_⟩, List.take_left⟩
    · rw [List.length_append]; omega
    · rw [List.count_append]; omega
    · rw [nonNegFrom_append]; exact ⟨hx, hzn⟩

/-- Cardinality form of `pathSet_prefix`. -/
lemma card_pathSet_prefix (x : List Bool) (h a b : ℕ) (hx : nonNegFrom h x = true) :
    ((pathSet (x.count true + a) (x.count false + b) h).filter
        (fun l => l.take x.length = x)).card = pathCount a b (endHeight h x) := by
  rw [pathSet_prefix x h a b hx, pathCount,
    Finset.card_image_of_injective _ (fun _ _ huv => List.append_cancel_left huv)]

/-- Every path in `pathSet a b h` ends at the same height `h + a − b`. -/
lemma endHeight_of_mem_pathSet {a b h : ℕ} {z : List Bool} (hz : z ∈ pathSet a b h) :
    endHeight h z + b = h + a := by
  rw [mem_pathSet] at hz
  have hcf := count_true_add_count_false z
  have := endHeight_add_count z h hz.2.2
  omega

/-- **The fibre over a fixed suffix.** -/
lemma pathSet_suffix (s : List Bool) (a b hm k : ℕ)
    (hbk : hm + a = k + b) (hs : nonNegFrom k s = true) :
    (pathSet (a + s.count true) (b + s.count false) hm).filter
        (fun v => v.drop (a + b) = s)
      = (pathSet a b hm).image (fun z => z ++ s) := by
  have hsl : s.length = s.count true + s.count false :=
    (count_true_add_count_false s).symm
  ext v
  simp only [Finset.mem_filter, Finset.mem_image, mem_pathSet]
  constructor
  · rintro ⟨⟨hlen, hcnt, hnn⟩, hdrop⟩
    have hcat := List.take_append_drop (a + b) v
    rw [hdrop] at hcat
    have hc2 := congrArg (fun u : List Bool => u.count true) hcat
    simp only [List.count_append] at hc2
    have hnn2 : nonNegFrom hm (v.take (a + b) ++ s) = true := by rw [hcat]; exact hnn
    rw [nonNegFrom_append] at hnn2
    refine ⟨v.take (a + b), ⟨?_, ?_, hnn2.1⟩, hcat⟩
    · rw [List.length_take]; omega
    · omega
  · rintro ⟨z, ⟨hzl, hzc, hzn⟩, rfl⟩
    have hze : endHeight hm z + b = hm + a :=
      endHeight_of_mem_pathSet (mem_pathSet.mpr ⟨hzl, hzc, hzn⟩)
    have hzk : endHeight hm z = k := by omega
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [List.length_append]; omega
    · rw [List.count_append]; omega
    · rw [nonNegFrom_append, hzk]; exact ⟨hzn, hs⟩
    · rw [← hzl]; exact List.drop_left

/-- **The joint fibre**: fixing both a prefix `x` (reaching height `hm`) and a
suffix `s` (starting at height `k`) leaves exactly the nonnegative bridges from
`hm` to `k` with `a` up-steps and `b` down-steps. -/
lemma pathSet_prefix_suffix (x s : List Bool) (h hm k a b : ℕ)
    (hx : nonNegFrom h x = true) (hxe : endHeight h x = hm)
    (hbk : hm + a = k + b) (hs : nonNegFrom k s = true) :
    (pathSet (x.count true + (a + s.count true))
             (x.count false + (b + s.count false)) h).filter
        (fun l => l.take x.length = x ∧ l.drop (x.length + (a + b)) = s)
      = (pathSet a b hm).image (fun z => x ++ (z ++ s)) := by
  rw [← Finset.filter_filter,
    pathSet_prefix x h (a + s.count true) (b + s.count false) hx, hxe,
    Finset.filter_image]
  simp only [List.drop_length_add_append]
  rw [pathSet_suffix s a b hm k hbk hs, Finset.image_image]
  rfl

/-- Cardinality form of `pathSet_prefix_suffix`. -/
lemma card_pathSet_prefix_suffix (x s : List Bool) (h hm k a b : ℕ)
    (hx : nonNegFrom h x = true) (hxe : endHeight h x = hm)
    (hbk : hm + a = k + b) (hs : nonNegFrom k s = true) :
    ((pathSet (x.count true + (a + s.count true))
              (x.count false + (b + s.count false)) h).filter
        (fun l => l.take x.length = x ∧ l.drop (x.length + (a + b)) = s)).card
      = pathCount a b hm := by
  rw [pathSet_prefix_suffix x s h hm k a b hx hxe hbk hs, pathCount,
    Finset.card_image_of_injective]
  intro u v huv
  exact List.append_cancel_right (List.append_cancel_left huv)

/-! ## The marginals over the concrete chain -/

/-- Counting Dyck words satisfying a property of their step list is the same
as counting paths in `pathSet n n 0` with that property. -/
theorem card_dyckWordN_filter (n : ℕ) (p : List Bool → Prop) [DecidablePred p] :
    ((univ : Finset (DyckWordN n)).filter (fun w => p (List.ofFn w.1))).card
      = ((pathSet n n 0).filter p).card := by
  apply Finset.card_bij (fun (x : DyckWordN n) _ => List.ofFn x.1)
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    have h := (isDyck_iff n x.1).mp x.2
    exact ⟨mem_pathSet.mpr ⟨by rw [List.length_ofFn]; omega, h.1, h.2⟩, hx.2⟩
  · intro x _ y _ hxy
    exact Subtype.ext (List.ofFn_injective hxy)
  · intro l hl
    rw [Finset.mem_filter] at hl
    have hl1 := mem_pathSet.mp hl.1
    have hcast : 2 * n = l.length := by omega
    have hofFn : List.ofFn (fun i : Fin (2 * n) => l.get (Fin.cast hcast i)) = l :=
      ofFn_get_cast hcast
    have hdyck : IsDyck n (fun i : Fin (2 * n) => l.get (Fin.cast hcast i)) := by
      rw [isDyck_iff, hofFn]; exact ⟨hl1.2.1, hl1.2.2⟩
    refine ⟨⟨_, hdyck⟩, ?_, hofFn⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [hofFn]; exact hl.2⟩

/-- **The `π_X` marginal** (paper eq. `eq:marginals`, first identity).  If the revealed
prefix `x` is a nonnegative path from `0` with `u` up-steps and `d` down-steps
— so it ends at height `h = u − d` — then the number of Dyck words of
semilength `n` that begin with `x` is the ballot number `B_{n−u}(h)`.
Dividing by `Fintype.card (DyckWordN n) = catalan n` gives `π_X(x)`. -/
theorem card_dyckWordN_prefix (n : ℕ) (x : List Bool) (hx : nonNegFrom 0 x = true)
    (hu : x.count true ≤ n) (hd : x.count false ≤ n) :
    ((univ : Finset (DyckWordN n)).filter
        (fun w => (List.ofFn w.1).take x.length = x)).card
      = ballot (n - x.count true) (endHeight 0 x) := by
  have he := endHeight_add_count x 0 hx
  rw [card_dyckWordN_filter n (fun l => l.take x.length = x)]
  have e1 : n = x.count true + (n - x.count true) := by omega
  have e2 : n = x.count false + (n - x.count false) := by omega
  rw [show pathSet n n 0 = pathSet (x.count true + (n - x.count true))
      (x.count false + (n - x.count false)) 0 from by rw [← e1, ← e2],
    card_pathSet_prefix x 0 (n - x.count true) (n - x.count false) hx, ballot,
    show n - x.count false = (n - x.count true) + endHeight 0 x from by omega]

/-- **The `π_XY` joint law** (paper eq. `eq:marginals`, third identity).  With a prefix
`x` reaching height `hm`, a suffix `s` starting at height `k`, and `N` chosen so
that the middle bridge has `N+k` up-steps and `N+hm` down-steps, the number of
Dyck words of semilength `n` with that prefix and that suffix is the bridge
count `G_N(hm,k)`. -/
theorem card_dyckWordN_prefix_suffix (n : ℕ) (x s : List Bool) (N hm k : ℕ)
    (hx : nonNegFrom 0 x = true) (hxe : endHeight 0 x = hm)
    (hs : nonNegFrom k s = true)
    (hu : x.count true + (N + k + s.count true) = n)
    (hd : x.count false + (N + hm + s.count false) = n) :
    ((univ : Finset (DyckWordN n)).filter
        (fun w => (List.ofFn w.1).take x.length = x ∧
          (List.ofFn w.1).drop (x.length + (N + k + (N + hm))) = s)).card
      = bridge N hm k := by
  rw [card_dyckWordN_filter n (fun l => l.take x.length = x ∧
      l.drop (x.length + (N + k + (N + hm))) = s),
    show pathSet n n 0 = pathSet (x.count true + (N + k + s.count true))
      (x.count false + (N + hm + s.count false)) 0 from by rw [hu, hd],
    card_pathSet_prefix_suffix x s 0 hm k (N + k) (N + hm) hx hxe (by omega) hs,
    bridge]

/-- `π_X(x) = B_{n−u}(h) / C_n` (paper eq. `eq:marginals`, first identity, as a
probability under the stationary law `pi'`). -/
theorem piX_eq (n : ℕ) (x : List Bool) (hx : nonNegFrom 0 x = true)
    (hu : x.count true ≤ n) (hd : x.count false ≤ n) :
    ∑ w ∈ (univ : Finset (DyckWordN n)).filter
        (fun w => (List.ofFn w.1).take x.length = x), pi' n w
      = (ballot (n - x.count true) (endHeight 0 x) : ℚ) / (catalan n : ℚ) := by
  simp only [pi', Finset.sum_const, card_dyckWordN_prefix n x hx hu hd,
    card_dyckWordN, nsmul_eq_mul, mul_one_div]

/-- `π_XY(x,y) = G_N(h,k) / C_n` (paper eq. `eq:marginals`, third identity, as a
probability under the stationary law `pi'`). -/
theorem piXY_eq (n : ℕ) (x s : List Bool) (N hm k : ℕ)
    (hx : nonNegFrom 0 x = true) (hxe : endHeight 0 x = hm)
    (hs : nonNegFrom k s = true)
    (hu : x.count true + (N + k + s.count true) = n)
    (hd : x.count false + (N + hm + s.count false) = n) :
    ∑ w ∈ (univ : Finset (DyckWordN n)).filter
        (fun w => (List.ofFn w.1).take x.length = x ∧
          (List.ofFn w.1).drop (x.length + (N + k + (N + hm))) = s), pi' n w
      = (bridge N hm k : ℚ) / (catalan n : ℚ) := by
  simp only [pi', Finset.sum_const,
    card_dyckWordN_prefix_suffix n x s N hm k hx hxe hs hu hd,
    card_dyckWordN, nsmul_eq_mul, mul_one_div]

/-! ## Towards the correlation bound: the two difference estimates of §`sec:corr`

The balanced correlation ratio of paper eq. `eq:RtobarR` is
`Rbar(h,k) = C(2n,n)·C(2N+h+k, N+k) / (C(2q+h,q)·C(2q+k,q))`, with `q = N+m`.
The two facts driving Lemma `lem:corr` are recorded here in exact multiplicative
form.  The logarithmic bound `eq:corrbound` built from them is
`Correlation.log_barR_le` (`Dyckcert/TowardsUpperBound/Correlation.lean`) and
`Correlation.corrbound` (`Dyckcert/TowardsUpperBound/CorrExact.lean`). -/

private lemma cross_mul_le {A A' B B' p p' r r' : ℕ}
    (hA : A * r = A' * p) (hB : B * r' = B' * p') (hpp : 0 < p * p')
    (key : r * p' ≤ p * r') : A' * B ≤ A * B' := by
  refine Nat.le_of_mul_le_mul_right ?_ hpp
  calc (A' * B) * (p * p') = (A' * p) * (B * p') := by ring
    _ = (A * r) * (B * p') := by rw [hA]
    _ = (A * B) * (r * p') := by ring
    _ ≤ (A * B) * (p * r') := Nat.mul_le_mul_left _ key
    _ = (A * p) * (B * r') := by ring
    _ = (A * p) * (B' * p') := by rw [hB]
    _ = (A * B') * (p * p') := by ring

/-- **Boundary monotonicity** (proof of Lemma `lem:corr`, the step `Δ_h F(h,0) ≤ 0`).  With
`q = N + m` the denominator exceeds the numerator by exactly `m(h+1) ≥ 0`, so
`Rbar(h+1,0) ≤ Rbar(h,0)`, here in cleared-denominator form. -/
theorem barR_boundary_antitone (N m h : ℕ) :
    (2 * N + h + 1).choose N * (2 * (N + m) + h).choose (N + m)
      ≤ (2 * N + h).choose N * (2 * (N + m) + h + 1).choose (N + m) := by
  have hA : (2 * N + h).choose N * (2 * N + h + 1)
      = (2 * N + h + 1).choose N * (N + h + 1) := by
    rw [Nat.choose_mul_succ_eq (2 * N + h) N,
      show 2 * N + h + 1 - N = N + h + 1 from by omega]
  have hB : (2 * (N + m) + h).choose (N + m) * (2 * (N + m) + h + 1)
      = (2 * (N + m) + h + 1).choose (N + m) * (N + m + h + 1) := by
    rw [Nat.choose_mul_succ_eq (2 * (N + m) + h) (N + m),
      show 2 * (N + m) + h + 1 - (N + m) = N + m + h + 1 from by omega]
  have key : (2 * N + h + 1) * (N + m + h + 1)
      ≤ (N + h + 1) * (2 * (N + m) + h + 1) := by
    have hid : (N + h + 1) * (2 * (N + m) + h + 1)
        = (2 * N + h + 1) * (N + m + h + 1) + m * (h + 1) := by ring
    omega
  exact cross_mul_le hA hB (by positivity) key

/-- **The mixed second difference** (proof of Lemma `lem:corr`).  In exact form: the only
`h,k`-coupling in `Rbar` is the middle binomial, and its mixed second difference
is the ratio `(2N+h+k+2)/(2N+h+k+1)`, i.e. `log(1 + 1/(2N+h+k+1))`. -/
theorem mixed_difference_identity (M r : ℕ) :
    (M + 2).choose (r + 1) * M.choose r * (M + 1)
      = (M + 1).choose (r + 1) * (M + 1).choose r * (M + 2) := by
  have h1 : (M + 2) * (M + 1).choose r = (M + 2).choose (r + 1) * (r + 1) :=
    Nat.add_one_mul_choose_eq (M + 1) r
  have h2 : (M + 1) * M.choose r = (M + 1).choose (r + 1) * (r + 1) :=
    Nat.add_one_mul_choose_eq M r
  have hpos : 0 < (r + 1) * (r + 1) := by positivity
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc (M + 2).choose (r + 1) * M.choose r * (M + 1) * ((r + 1) * (r + 1))
      = ((M + 2).choose (r + 1) * (r + 1)) * ((M + 1) * M.choose r) * (r + 1) := by
        ring
    _ = ((M + 2) * (M + 1).choose r) * ((M + 1).choose (r + 1) * (r + 1))
          * (r + 1) := by rw [h1, h2]
    _ = (M + 1).choose (r + 1) * (M + 1).choose r * (M + 2) * ((r + 1) * (r + 1)) := by
        ring

end Bridge

end DyckCert
