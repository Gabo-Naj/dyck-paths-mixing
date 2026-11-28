/-
Paper §`sec:mixing` ("Continuous time: entropy decay"), first claim:

  "The legal-transposition graph is connected: whenever a `D` precedes a later
  `U`, swapping that pair raises all intervening heights and is always legal,
  and repeating such swaps reaches `UⁿDⁿ`."

The potential decreased by each raising swap is the sum of the positions of
the up-steps; the only word with no `D` before a later `U` is `UⁿDⁿ`.
-/
import Dyckcert.SpectralGap.GapUpper
namespace DyckCert
namespace PointMass

open Finset

/-- The mountain word `UⁿDⁿ`. -/
def mountain (n : ℕ) : DyckWordN n := ⟨fun i => decide ((i : ℕ) < n), mountain_isDyck n⟩

/-- **A raising swap is a legal edge.** If a `D` at `i` precedes a `U` at
`j > i`, then swapping them is legal and moves to a different word. -/
theorem adj_raise (n : ℕ) (x : DyckWordN n) {i j : Fin (2 * n)} (hij : i < j)
    (hi : x.1 i = false) (hj : x.1 j = true) :
    Adj n x ⟨swapWord n x.1 i j, isDyck_swap_of_lt x.1 x.2 i j hij hi hj⟩ := by
  refine ⟨?_, i, j, hij, step_eq_of_legal x i j _⟩
  intro h
  have h' := congrArg (fun z : DyckWordN n => z.1 i) h
  simp only [swapWord, Function.comp_apply, Equiv.swap_apply_left] at h'
  rw [hi, hj] at h'
  exact Bool.false_ne_true h'

/-- Potential: the sum of the positions of the up-steps. -/
def upPos (n : ℕ) (w : Fin (2 * n) → Bool) : ℕ :=
  ∑ m : Fin (2 * n), if w m then (m : ℕ) else 0

/-- A swap of a `D` at `i` with a `U` at `j` moves one up-step from `j` to `i`. -/
lemma upPos_swap (n : ℕ) (w : Fin (2 * n) → Bool) {i j : Fin (2 * n)} (hne : i ≠ j)
    (hi : w i = false) (hj : w j = true) :
    upPos n (swapWord n w i j) + (j : ℕ) = upPos n w + (i : ℕ) := by
  unfold upPos
  have hj' : j ∈ (univ : Finset (Fin (2 * n))).erase i := mem_erase.2 ⟨hne.symm, mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ hj',
    ← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ hj']
  have hrest : ∑ m ∈ ((univ : Finset (Fin (2 * n))).erase i).erase j,
        (if swapWord n w i j m then (m : ℕ) else 0)
      = ∑ m ∈ ((univ : Finset (Fin (2 * n))).erase i).erase j,
        (if w m then (m : ℕ) else 0) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmj : m ≠ j := (mem_erase.1 hm).1
    have hmi : m ≠ i := (mem_erase.1 (mem_erase.1 hm).2).1
    simp only [swapWord, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hmi hmj]
  rw [hrest]
  simp only [swapWord, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    hi, hj, if_true, Bool.false_eq_true, if_false]
  omega

/-- The only Dyck word with no `D` before a later `U` is the mountain `UⁿDⁿ`. -/
lemma eq_mountain_of_no_DU (n : ℕ) (x : DyckWordN n)
    (h : ∀ i j : Fin (2 * n), i < j → x.1 i = false → x.1 j = true → False) :
    x = mountain n := by
  have hcard := card_true_of_isDyck x.1 x.2
  apply Subtype.ext
  funext m
  show x.1 m = decide ((m : ℕ) < n)
  by_cases hm : x.1 m = true
  · have hsub : (univ.filter fun i : Fin (2 * n) => (i : ℕ) < (m : ℕ) + 1)
        ⊆ univ.filter fun i : Fin (2 * n) => x.1 i = true := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      rcases Nat.lt_or_ge (i : ℕ) m with hlt | hge
      · by_contra hne
        exact h i m hlt (by simpa using hne) hm
      · rw [show i = m from Fin.ext (by omega)]; exact hm
    have hc := card_le_card hsub
    rw [card_filter_val_lt, hcard] at hc
    have hm2 := m.isLt
    rw [hm]
    exact (decide_eq_true (by omega)).symm
  · have hm' : x.1 m = false := by simpa using hm
    have hsub : (univ.filter fun i : Fin (2 * n) => x.1 i = true)
        ⊆ univ.filter fun i : Fin (2 * n) => (i : ℕ) < (m : ℕ) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      by_contra hge
      rcases Nat.lt_or_ge (m : ℕ) i with hlt | hle
      · exact h m i hlt hm' hi
      · rw [show i = m from Fin.ext (by omega)] at hi; exact hm hi
    have hc := card_le_card hsub
    rw [card_filter_val_lt, hcard] at hc
    rw [hm']
    exact (decide_eq_false (by omega)).symm

/-- **Every Dyck word reaches `UⁿDⁿ` by raising swaps** (each a legal edge). -/
theorem reflTransGen_mountain (n : ℕ) (x : DyckWordN n) :
    Relation.ReflTransGen (Adj n) x (mountain n) := by
  induction hk : upPos n x.1 using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    by_cases hDU : ∃ i j : Fin (2 * n), i < j ∧ x.1 i = false ∧ x.1 j = true
    · obtain ⟨i, j, hij, hi, hj⟩ := hDU
      set y : DyckWordN n := ⟨swapWord n x.1 i j, isDyck_swap_of_lt x.1 x.2 i j hij hi hj⟩
      have hxy : Adj n x y := adj_raise n x hij hi hj
      have hpot := upPos_swap n x.1 (ne_of_lt hij) hi hj
      have hlt : upPos n y.1 < k := by
        have hij' : (i : ℕ) < j := hij
        show upPos n (swapWord n x.1 i j) < k
        omega
      exact Relation.ReflTransGen.head hxy (ih _ hlt y rfl)
    · have hx : x = mountain n :=
        eq_mountain_of_no_DU n x fun i j hij hi hj => hDU ⟨i, j, hij, hi, hj⟩
      rw [hx]

/-- **The legal-transposition graph is connected** (paper §`sec:mixing`): any
two Dyck words are joined by a path of legal transpositions. -/
theorem adj_connected (n : ℕ) (x y : DyckWordN n) : Relation.ReflTransGen (Adj n) x y := by
  have hrev : ∀ {a b : DyckWordN n}, Relation.ReflTransGen (Adj n) a b →
      Relation.ReflTransGen (Adj n) b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (adj_symm hbc) ih
  exact (reflTransGen_mountain n x).trans (hrev (reflTransGen_mountain n y))

/-- The legal-transposition graph as a `SimpleGraph`. -/
def legalGraph (n : ℕ) : SimpleGraph (DyckWordN n) where
  Adj := Adj n
  symm := ⟨fun _ _ h => adj_symm h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **The legal-transposition graph is connected**, as a `SimpleGraph`
(for every `n`, including the one-vertex case `n = 0`). -/
theorem legalGraph_connected (n : ℕ) : (legalGraph n).Connected := by
  haveI : Nonempty (DyckWordN n) := ⟨mountain n⟩
  refine SimpleGraph.Connected.mk fun x y => ?_
  have h := adj_connected n x y
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ hzy ih => exact ih.trans (SimpleGraph.Adj.reachable (show (legalGraph n).Adj _ _ from hzy))

end PointMass
end DyckCert
