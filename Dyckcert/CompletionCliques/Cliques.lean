/-
Paper §`sec:cliques`: the Catalan matroid and completion cliques.

* §1  Dyck words as bases of the Catalan matroid: the characterisation
  `b_j ≤ 2j − 1` of the up-step set (paper eq. `eq:catalan`), in both directions.
* §2  Completion cliques `C_I`, completion degrees `d(I)` (paper eq. `eq:clique`),
  and the fact that every legal edge lies in exactly one completion clique (the
  decomposition behind eq. `eq:cliqueform`).

The ordered-degree lemma `d(I_j(B)) ≥ j` (paper Lemma `lem:ordered`) is in
`Dyckcert/TowardsUpperBound/OrderedDegree.lean`.

Positions are `0`-indexed here, so the paper's `b_j ≤ 2j − 1` reads
`(i : ℕ) + 2 ≤ 2 * upRank n x i` for an up-step at position `i`.
-/
import Dyckcert.TowardsUpperBound.Marginals
import Dyckcert.SpectralGap.GapUpper
namespace DyckCert
namespace Cliques

open Finset
open TwoEnded Marginals

/-! ## §1  Dyck words as bases of the Catalan matroid -/

/-- The height after `k` letters is `2·(#up-steps before k) − k`. -/
lemma height_eq_upCount (n : ℕ) (w : Fin (2 * n) → Bool) {k : ℕ} (hk : k ≤ 2 * n) :
    height n w k = 2 * (upCount n w k : ℤ) - k := by
  have h := card_filter_lt_split (2 * n) k w
  rw [min_eq_left hk] at h
  simp only [height, upCount]
  omega

/-- The up-step positions of a Dyck word: the basis `B` of the paper. -/
def upSet (n : ℕ) (x : DyckWordN n) : Finset (Fin (2 * n)) :=
  univ.filter fun i => x.1 i = true

@[simp] lemma mem_upSet (n : ℕ) (x : DyckWordN n) (i : Fin (2 * n)) :
    i ∈ upSet n x ↔ x.1 i = true := by simp [upSet]

/-- A basis of the Catalan matroid has `n` elements. -/
@[simp] lemma card_upSet (n : ℕ) (x : DyckWordN n) : (upSet n x).card = n :=
  card_true_of_isDyck x.1 x.2

/-- **The Catalan condition** (paper eq. `eq:catalan`): writing `B = {b_1 < … < b_n}`
for the up-step set of a Dyck word, `b_j ≤ 2j − 1`.  With `0`-indexed
positions and `upRank` the (1-based) rank of `i` among the up-steps, this is
`i + 2 ≤ 2 · rk(i)`. -/
theorem catalan_bound (n : ℕ) (x : DyckWordN n) (i : Fin (2 * n))
    (hi : x.1 i = true) : (i : ℕ) + 2 ≤ 2 * upRank n x i := by
  have h1 : height n x.1 ((i : ℕ) + 1) = height n x.1 (i : ℕ) + 1 := by
    rw [height_succ n x.1 (i : ℕ) i.isLt]
    simp [hi]
  have h0 := x.2.1 (i : ℕ) (le_of_lt i.isLt)
  have h2 := height_eq_upCount n x.1 (k := (i : ℕ) + 1) (by omega)
  rw [upRank_eq_upCount]
  omega

/-- **Converse of the Catalan condition**: a word with `n` up-steps all of
whose up-steps satisfy `b_j ≤ 2j − 1` is a Dyck word. -/
theorem isDyck_of_catalan (n : ℕ) (w : Fin (2 * n) → Bool)
    (hcard : (univ.filter fun i : Fin (2 * n) => w i = true).card = n)
    (hb : ∀ i : Fin (2 * n), w i = true →
      (i : ℕ) + 2 ≤ 2 * upCount n w ((i : ℕ) + 1)) :
    IsDyck n w := by
  classical
  have hfil : (univ.filter fun i : Fin (2 * n) => (i : ℕ) < 2 * n ∧ w i = true)
      = (univ.filter fun i : Fin (2 * n) => w i = true) := by
    ext i; simp [i.isLt]
  have htop : upCount n w (2 * n) = n := by
    unfold upCount; rw [hfil, hcard]
  have hend : height n w (2 * n) = 0 := by
    rw [height_eq_upCount n w (le_refl _), htop]; push_cast; ring
  refine ⟨fun k hk => ?_, hend⟩
  by_contra hneg
  push_neg at hneg
  -- the first index `≥ k` at which the height is nonnegative again
  have hex : ∃ d : ℕ, 0 ≤ height n w (k + d) := ⟨2 * n - k, by
    rw [show k + (2 * n - k) = 2 * n by omega, hend]⟩
  classical
  set d := Nat.find hex with hd
  have hdspec : 0 ≤ height n w (k + d) := Nat.find_spec hex
  have hdle : d ≤ 2 * n - k := Nat.find_le (by
    rw [show k + (2 * n - k) = 2 * n by omega, hend])
  have hd0 : d ≠ 0 := by
    intro h
    rw [h, Nat.add_zero] at hdspec
    omega
  have hprev : ¬ (0 ≤ height n w (k + (d - 1))) := Nat.find_min hex (by omega)
  push_neg at hprev
  have hlt : k + (d - 1) < 2 * n := by omega
  have hstep := height_succ n w (k + (d - 1)) hlt
  rw [show k + (d - 1) + 1 = k + d by omega] at hstep
  set i : Fin (2 * n) := ⟨k + (d - 1), hlt⟩ with hidef
  have hwi : w i = true := by
    by_contra hfalse
    simp only [Bool.not_eq_true] at hfalse
    rw [hfalse] at hstep
    simp at hstep
    omega
  rw [hwi] at hstep
  simp only [if_true] at hstep
  have hzero : height n w (k + d) = 0 := by omega
  have h2 := height_eq_upCount n w (k := k + d) (by omega)
  have hbi := hb i hwi
  simp only [hidef] at hbi
  rw [show k + (d - 1) + 1 = k + d by omega] at hbi
  omega

/-! ## §2  Completion cliques -/

/-- A Dyck word is determined by its up-step set. -/
lemma upSet_injective (n : ℕ) {x y : DyckWordN n} (h : upSet n x = upSet n y) :
    x = y := by
  apply Subtype.ext
  funext i
  have hi : (i ∈ upSet n x) ↔ (i ∈ upSet n y) := by rw [h]
  simp only [mem_upSet] at hi
  cases hx : x.1 i
  · cases hy : y.1 i
    · rfl
    · exact absurd (hi.mpr hy) (by simp [hx])
  · exact (hi.mp hx).symm

/-- The completion clique `C_I` of a set `I`: Dyck words whose up-step set
contains `I` (paper eq. `eq:clique`). -/
def clique (n : ℕ) (I : Finset (Fin (2 * n))) : Finset (DyckWordN n) :=
  univ.filter fun x => I ⊆ upSet n x

@[simp] lemma mem_clique (n : ℕ) (I : Finset (Fin (2 * n))) (x : DyckWordN n) :
    x ∈ clique n I ↔ I ⊆ upSet n x := by simp [clique]

/-- Completion degree `d(I) = |C_I|`. -/
def cdeg (n : ℕ) (I : Finset (Fin (2 * n))) : ℕ := (clique n I).card

/-- A member of the clique of an `(n−1)`-set has exactly one extra up-step. -/
lemma upSet_sdiff_card (n : ℕ) {I : Finset (Fin (2 * n))} (hI : I.card = n - 1)
    (hn : 1 ≤ n) {x : DyckWordN n} (hx : x ∈ clique n I) :
    (upSet n x \ I).card = 1 := by
  rw [mem_clique] at hx
  rw [card_sdiff, inter_eq_left.mpr hx, card_upSet, hI]
  omega

/-- Effect of a legal transposition on the up-step set: swapping a `true` at
`i` with a `false` at `j` replaces `i` by `j`. -/
lemma upSet_of_swapWord (n : ℕ) (x : DyckWordN n) (y : DyckWordN n)
    (i j : Fin (2 * n)) (hij : i ≠ j) (hi : x.1 i = true) (hj : x.1 j = false)
    (hy : y.1 = swapWord n x.1 i j) :
    upSet n y = insert j ((upSet n x).erase i) := by
  ext m
  simp only [mem_upSet, hy, swapWord, Function.comp_apply, mem_insert, mem_erase]
  rcases eq_or_ne m i with rfl | hmi
  · rw [Equiv.swap_apply_left]
    simp [hj, hij, hi]
  · rcases eq_or_ne m j with rfl | hmj
    · rw [Equiv.swap_apply_right]
      simp [hi]
    · rw [Equiv.swap_apply_of_ne_of_ne hmi hmj]
      simp [hmj, hmi]

/-- The two swapped letters of a legal move differ. -/
lemma adj_letters_ne (n : ℕ) {x y : DyckWordN n} (h : Adj n x y) :
    ∃ i j : Fin (2 * n), i ≠ j ∧ x.1 i = true ∧ x.1 j = false ∧
      y.1 = swapWord n x.1 i j := by
  obtain ⟨i, j, hij, hy⟩ := adj_swapWord h
  have hne : x.1 i ≠ x.1 j := by
    intro heq
    apply h.1
    apply Subtype.ext
    rw [hy]
    funext m
    simp only [swapWord, Function.comp_apply]
    rcases eq_or_ne m i with rfl | hmi
    · rw [Equiv.swap_apply_left, ← heq]
    · rcases eq_or_ne m j with rfl | hmj
      · rw [Equiv.swap_apply_right, heq]
      · rw [Equiv.swap_apply_of_ne_of_ne hmi hmj]
  cases hxi : x.1 i
  · cases hxj : x.1 j
    · rw [hxi, hxj] at hne; exact absurd rfl hne
    · refine ⟨j, i, (ne_of_lt hij).symm, hxj, hxi, ?_⟩
      rw [hy]
      unfold swapWord
      rw [Equiv.swap_comm]
  · cases hxj : x.1 j
    · exact ⟨i, j, ne_of_lt hij, hxi, hxj, hy⟩
    · rw [hxi, hxj] at hne; exact absurd rfl hne

/-- Adjacent words share exactly `n − 1` up-steps (their common facet). -/
lemma adj_inter_card (n : ℕ) {x y : DyckWordN n} (h : Adj n x y) :
    (upSet n x ∩ upSet n y).card = n - 1 := by
  obtain ⟨i, j, hij, hi, hj, hy⟩ := adj_letters_ne n h
  rw [upSet_of_swapWord n x y i j hij hi hj hy]
  have hjx : j ∉ upSet n x := by simp [mem_upSet, hj]
  have hins : upSet n x ∩ insert j ((upSet n x).erase i)
      = upSet n x ∩ (upSet n x).erase i := by
    ext m
    simp only [mem_inter, mem_insert, mem_erase]
    constructor
    · rintro ⟨hm, rfl | hm2⟩
      · exact absurd hm hjx
      · exact ⟨hm, hm2⟩
    · rintro ⟨hm, hm2⟩
      exact ⟨hm, Or.inr hm2⟩
  rw [hins, inter_eq_right.mpr (erase_subset _ _), card_erase_of_mem
    (by simp [mem_upSet, hi]), card_upSet]

/-- A member of the clique of an `(n−1)`-set is `I` plus one element. -/
lemma exists_insert_of_mem_clique (n : ℕ) {I : Finset (Fin (2 * n))}
    (hI : I.card = n - 1) (hn : 1 ≤ n) {x : DyckWordN n} (hx : x ∈ clique n I) :
    ∃ a, a ∉ I ∧ upSet n x = insert a I := by
  obtain ⟨a, ha⟩ := card_eq_one.mp (upSet_sdiff_card n hI hn hx)
  refine ⟨a, ?_, ?_⟩
  · have : a ∈ upSet n x \ I := by rw [ha]; exact mem_singleton_self a
    exact (mem_sdiff.mp this).2
  · have hu := Finset.union_sdiff_of_subset ((mem_clique n I x).mp hx)
    rw [ha] at hu
    rw [insert_eq, union_comm]
    exact hu.symm

/-- Distinct members of one completion clique are adjacent (paper §`sec:cliques`). -/
lemma adj_of_mem_clique (n : ℕ) {I : Finset (Fin (2 * n))}
    (hI : I.card = n - 1) (hn : 1 ≤ n) {x y : DyckWordN n}
    (hx : x ∈ clique n I) (hy : y ∈ clique n I) (hne : x ≠ y) : Adj n x y := by
  obtain ⟨a, haI, hax⟩ := exists_insert_of_mem_clique n hI hn hx
  obtain ⟨b, hbI, hby⟩ := exists_insert_of_mem_clique n hI hn hy
  have hab : a ≠ b := by
    rintro rfl
    exact hne (upSet_injective n (hax.trans hby.symm))
  have hxa : x.1 a = true := by
    have : a ∈ upSet n x := by rw [hax]; exact mem_insert_self a I
    simpa [mem_upSet] using this
  have hxb : x.1 b = false := by
    have : b ∉ upSet n x := by
      rw [hax]; simp [hab.symm, hbI]
    simpa [mem_upSet] using this
  have hswap : swapWord n x.1 a b = y.1 := by
    funext m
    simp only [swapWord, Function.comp_apply]
    rcases eq_or_ne m a with rfl | hma
    · rw [Equiv.swap_apply_left, hxb]
      have : m ∉ upSet n y := by rw [hby]; simp [hab, haI]
      simpa [mem_upSet] using (Bool.not_eq_true _).mp (by simpa using this)
    · rcases eq_or_ne m b with rfl | hmb
      · rw [Equiv.swap_apply_right, hxa]
        have hym : y.1 m = true := by
          have : m ∈ upSet n y := by rw [hby]; exact mem_insert_self m I
          simpa [mem_upSet] using this
        exact hym.symm
      · rw [Equiv.swap_apply_of_ne_of_ne hma hmb]
        have h1 : (x.1 m = true) ↔ m ∈ I := by
          rw [show (x.1 m = true) ↔ m ∈ upSet n x from (mem_upSet n x m).symm, hax]
          simp [hma]
        have h2 : (y.1 m = true) ↔ m ∈ I := by
          rw [show (y.1 m = true) ↔ m ∈ upSet n y from (mem_upSet n y m).symm, hby]
          simp [hmb]
        cases hxm : x.1 m
        · cases hym : y.1 m
          · rfl
          · exact absurd (h1.mpr (h2.mp hym)) (by simp [hxm])
        · exact (h2.mpr (h1.mp hxm)).symm
  have hdy : IsDyck n (swapWord n x.1 a b) := by rw [hswap]; exact y.2
  refine ⟨hne, ?_⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, b, hlt, by
      rw [step_eq_of_legal x a b hdy]
      exact Subtype.ext hswap⟩
  · have hswap' : swapWord n x.1 b a = y.1 := by
      rw [← hswap]
      unfold swapWord
      rw [Equiv.swap_comm]
    exact ⟨b, a, hgt, by
      rw [step_eq_of_legal x b a (by rw [hswap']; exact y.2)]
      exact Subtype.ext hswap'⟩

/-- **Every legal edge lies in exactly one completion clique**, that of the
common facet `I = B ∩ B'` (paper §`sec:cliques`). -/
lemma clique_filter_of_adj (n : ℕ) {x y : DyckWordN n} (h : Adj n x y) :
    (((univ : Finset (Fin (2 * n))).powersetCard (n - 1)).filter
        fun I => x ∈ clique n I ∧ y ∈ clique n I)
      = {upSet n x ∩ upSet n y} := by
  ext I
  simp only [mem_filter, Finset.mem_powersetCard, mem_singleton, mem_clique,
    subset_univ, true_and]
  constructor
  · rintro ⟨hcard, hIx, hIy⟩
    have hsub : I ⊆ upSet n x ∩ upSet n y := subset_inter hIx hIy
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [adj_inter_card n h, hcard]
  · rintro rfl
    exact ⟨adj_inter_card n h, inter_subset_left, inter_subset_right⟩

/-- A distinct non-adjacent pair lies in no common completion clique. -/
lemma clique_filter_of_not_adj (n : ℕ) (hn : 1 ≤ n) {x y : DyckWordN n}
    (hne : x ≠ y) (hnadj : ¬ Adj n x y) :
    (((univ : Finset (Fin (2 * n))).powersetCard (n - 1)).filter
        fun I => x ∈ clique n I ∧ y ∈ clique n I) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro I hI
  simp only [mem_filter, Finset.mem_powersetCard, subset_univ, true_and] at hI
  exact hnadj (adj_of_mem_clique n hI.1 hn hI.2.1 hI.2.2 hne)

/-- `Ψ` vanishes on the diagonal. -/
lemma psi_self (a : ℝ) : psi a a = 0 := by simp [psi]

end Cliques
end DyckCert
