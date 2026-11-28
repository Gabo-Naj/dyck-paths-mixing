/-
Internal assemblies of the upper bound (paper §`sec:oneside`–§`sec:mlsi`).

Everything here is proved. The one-sided factorization enters as the named hypothesis
`CGMFactorization`, which `OneSided.cgmFactorization_of_abstract` discharges from the
Cryan–Guo–Mousa entropy contraction `OneSided.CGMContraction`. The defective MLSI
(paper Proposition `prop:mlsi`) is `defective_MLSI_of`. The final assembly of Theorem
`thm:main` is `mixing_upper_main` (`Dyckcert/Core.lean`), restated in `Dyckcert/Main.lean`.
-/
import Dyckcert.TowardsUpperBound.Marginals
import Dyckcert.UpperBound.UpperInternal
import Dyckcert.SpectralGap.Sectors
import Dyckcert.Setup.Stationary
namespace DyckCert
namespace UpperAssembly

open Finset
open Marginals TwoEnded

/-! ## §1  Reverse–complement is an automorphism of the legal-edge graph

The reverse–complement involution `rcDyck` of `Dyckcert/TowardsUpperBound/Marginals.lean` is a
bijection of `DyckWordN n`; here we check that it carries legal transpositions
to legal transpositions, so that it preserves the entropy dissipation
`diss`. -/

lemma rev_eq_iff {N : ℕ} (i k : Fin N) : Fin.rev k = i ↔ k = Fin.rev i := by
  constructor
  · intro h; rw [← h, Fin.rev_rev]
  · intro h; rw [h, Fin.rev_rev]

/-- Conjugating a transposition by the reversal permutation. -/
lemma swap_rev {N : ℕ} (i j k : Fin N) :
    Equiv.swap i j (Fin.rev k) = Fin.rev (Equiv.swap (Fin.rev i) (Fin.rev j) k) := by
  by_cases h1 : k = Fin.rev i
  · subst h1
    rw [Fin.rev_rev, Equiv.swap_apply_left, Equiv.swap_apply_left, Fin.rev_rev]
  · by_cases h2 : k = Fin.rev j
    · subst h2
      rw [Fin.rev_rev, Equiv.swap_apply_right, Equiv.swap_apply_right, Fin.rev_rev]
    · have h1' : Fin.rev k ≠ i := fun h => h1 ((rev_eq_iff i k).mp h)
      have h2' : Fin.rev k ≠ j := fun h => h2 ((rev_eq_iff j k).mp h)
      rw [Equiv.swap_apply_of_ne_of_ne h1' h2',
        Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Reverse–complement intertwines the transposition at `(i,j)` with the one
at the reversed positions. -/
lemma rcWord_swapWord (n : ℕ) (w : Fin (2 * n) → Bool) (i j : Fin (2 * n)) :
    rcWord n (swapWord n w i j) = swapWord n (rcWord n w) (Fin.rev i) (Fin.rev j) := by
  funext k
  simp only [rcWord, swapWord, Function.comp_apply]
  rw [swap_rev]

lemma rev_lt_rev_of_lt {n : ℕ} {i k : Fin (2 * n)} (h : i < k) :
    Fin.rev k < Fin.rev i := by
  have hi := i.isLt
  have hk := k.isLt
  have hvi : (Fin.rev i : ℕ) = 2 * n - (i + 1) := Fin.val_rev i
  have hvk : (Fin.rev k : ℕ) = 2 * n - (k + 1) := Fin.val_rev k
  have h' : (i : ℕ) < (k : ℕ) := h
  rw [Fin.lt_def, hvi, hvk]
  omega

/-- One direction of the automorphism property. -/
lemma adj_rcDyck_of (n : ℕ) {x y : DyckWordN n} (h : Adj n x y) :
    Adj n (rcDyck n x) (rcDyck n y) := by
  obtain ⟨hne, i, k, hik, hy⟩ := (adj_iff x y).mp h
  have hne' : rcDyck n x ≠ rcDyck n y := fun he =>
    hne ((rcDyck_involutive n).injective he)
  have hval : (rcDyck n y).1 = swapWord n (rcDyck n x).1 (Fin.rev k) (Fin.rev i) := by
    show rcWord n y.1 = _
    rw [hy, rcWord_swapWord]
    exact swapWord_comm n (rcWord n x.1) (Fin.rev i) (Fin.rev k)
  exact (adj_iff _ _).mpr ⟨hne', _, _, rev_lt_rev_of_lt hik, hval⟩

/-- **Reverse–complement is a graph automorphism** of the legal-transposition
graph (paper §`sec:oneside`, the symmetry used to pass from the left to the right
factorization, `eq:onesideD`). -/
theorem adj_rcDyck (n : ℕ) (x y : DyckWordN n) :
    Adj n x y ↔ Adj n (rcDyck n x) (rcDyck n y) := by
  refine ⟨adj_rcDyck_of n, fun h => ?_⟩
  have h2 := adj_rcDyck_of n h
  rwa [rcDyck_rcDyck, rcDyck_rcDyck] at h2

/-! ## §2  Transport of the dissipation along the reverse complement -/

/-- The reverse–complement involution as an `Equiv`. -/
def rcEquiv (n : ℕ) : DyckWordN n ≃ DyckWordN n :=
  (rcDyck_involutive n).toPerm (rcDyck n)

lemma rcEquiv_apply (n : ℕ) (x : DyckWordN n) : rcEquiv n x = rcDyck n x := rfl

lemma sum_sum_rcDyck (n : ℕ) (F : DyckWordN n → DyckWordN n → ℝ) :
    ∑ x, ∑ y, F (rcDyck n x) (rcDyck n y) = ∑ x, ∑ y, F x y := by
  have h1 : ∑ x, ∑ y, F (rcDyck n x) (rcDyck n y)
      = ∑ x, (fun u => ∑ y, F u (rcDyck n y)) (rcDyck n x) := rfl
  rw [h1, sum_rcDyck n (fun u => ∑ y, F u (rcDyck n y))]
  exact Finset.sum_congr rfl fun u _ => sum_rcDyck n (F u)

/-- **The entropy dissipation is invariant under reverse complement.** -/
theorem diss_rcDyck (n : ℕ) (f : DyckWordN n → ℝ) :
    diss n (fun x => f (rcDyck n x)) = diss n f := by
  classical
  unfold diss
  congr 1
  have hpt : ∀ x y : DyckWordN n,
      (if Adj n x y then psi (f (rcDyck n x)) (f (rcDyck n y)) else 0)
        = (fun u v : DyckWordN n => if Adj n u v then psi (f u) (f v) else 0)
            (rcDyck n x) (rcDyck n y) := by
    intro x y
    by_cases h : Adj n x y
    · simp only [h, if_true, (adj_rcDyck n x y).mp h]
    · have h' : ¬ Adj n (rcDyck n x) (rcDyck n y) := fun hc =>
        h ((adj_rcDyck n x y).mpr hc)
      simp only [h, h', if_false]
  calc ∑ x, ∑ y, (if Adj n x y then psi (f (rcDyck n x)) (f (rcDyck n y)) else 0)
      = ∑ x, ∑ y, (fun u v : DyckWordN n => if Adj n u v then psi (f u) (f v) else 0)
          (rcDyck n x) (rcDyck n y) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hpt x y
    _ = ∑ x, ∑ y, (if Adj n x y then psi (f x) (f y) else 0) :=
        sum_sum_rcDyck n (fun u v => if Adj n u v then psi (f u) (f v) else 0)

/-! ## §3  Transport of the conditional entropies along a bijection

If `key₁ = key₂ ∘ e` and `g₁ = g₂ ∘ e` for a bijection `e` of the state space,
then the two conditional entropies agree: the fibre partitions correspond
under `e`, with equal cardinalities and equal fibrewise entropies. -/

variable {κ : Type*} [DecidableEq κ]

lemma sum_filter_transport (n : ℕ) (e : DyckWordN n ≃ DyckWordN n)
    (key1 key2 : DyckWordN n → κ) (hk : ∀ x, key1 x = key2 (e x)) (k : κ)
    (G1 G2 : DyckWordN n → ℝ) (hG : ∀ x, G1 x = G2 (e x)) :
    ∑ x ∈ univ.filter (fun x => key1 x = k), G1 x
      = ∑ y ∈ univ.filter (fun y => key2 y = k), G2 y := by
  rw [Finset.sum_filter, Finset.sum_filter,
    ← Equiv.sum_comp e (fun y => if key2 y = k then G2 y else 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hk x, hG x]

lemma card_filter_transport (n : ℕ) (e : DyckWordN n ≃ DyckWordN n)
    (key1 key2 : DyckWordN n → κ) (hk : ∀ x, key1 x = key2 (e x)) (k : κ) :
    (univ.filter fun x => key1 x = k).card = (univ.filter fun y => key2 y = k).card := by
  refine Finset.card_equiv e ?_
  intro x
  simp only [mem_filter, mem_univ, true_and, hk x]

lemma image_transport (n : ℕ) (e : DyckWordN n ≃ DyckWordN n)
    (key1 key2 : DyckWordN n → κ) (hk : ∀ x, key1 x = key2 (e x)) :
    (univ : Finset (DyckWordN n)).image key1 = univ.image key2 := by
  ext k
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨e x, by rw [← hk x]; exact hx⟩
  · rintro ⟨y, hy⟩
    exact ⟨e.symm y, by rw [hk, Equiv.apply_symm_apply]; exact hy⟩

lemma entOn_transport (n : ℕ) (e : DyckWordN n ≃ DyckWordN n)
    (key1 key2 : DyckWordN n → κ) (hk : ∀ x, key1 x = key2 (e x)) (k : κ)
    (G1 G2 : DyckWordN n → ℝ) (hG : ∀ x, G1 x = G2 (e x)) :
    entOn n (univ.filter fun x => key1 x = k) G1
      = entOn n (univ.filter fun y => key2 y = k) G2 := by
  have hc := card_filter_transport n e key1 key2 hk k
  have h1 : ∑ x ∈ univ.filter (fun x => key1 x = k), G1 x * Real.log (G1 x)
      = ∑ y ∈ univ.filter (fun y => key2 y = k), G2 y * Real.log (G2 y) :=
    sum_filter_transport n e key1 key2 hk k _ _ (fun x => by rw [hG x])
  have h2 := sum_filter_transport n e key1 key2 hk k G1 G2 hG
  simp only [entOn, avgOn]
  rw [hc, h1, h2]

/-- **Conditional entropy is invariant under transport by a bijection.** -/
theorem entCond_transport (n : ℕ) (e : DyckWordN n ≃ DyckWordN n)
    (key1 key2 : DyckWordN n → κ) (hk : ∀ x, key1 x = key2 (e x))
    (G1 G2 : DyckWordN n → ℝ) (hG : ∀ x, G1 x = G2 (e x)) :
    entCond n key1 G1 = entCond n key2 G2 := by
  unfold entCond
  rw [image_transport n e key1 key2 hk]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [card_filter_transport n e key1 key2 hk k,
    entOn_transport n e key1 key2 hk k G1 G2 hG]

/-! ## §4  The right-hand one-sided factorization, from the left-hand one -/

/-- **The one-sided (prefix) entropy factorization** `∑_{s<n} R^U_s(f) ≤ D_n(f)`,
eq. `eq:oneside`, the conclusion of paper Proposition `prop:oneside`.  It is proved
from the Cryan–Guo–Mousa entropy contraction `OneSided.CGMContraction`
(M. Cryan, H. Guo, G. Mousa, *Modified log-Sobolev inequalities for strongly
log-concave distributions*, Ann. Probab. 49 (2021) 506–525) by
`OneSided.cgmFactorization_of_abstract`.

`oneSided_factorization_right_of_CGM` below derives the right-hand factorization
from it. -/
def CGMFactorization : Prop :=
  ∀ (n : ℕ) (f : DyckWordN n → ℝ), (∀ x, 0 < f x) →
    ∑ s ∈ Finset.range n, entCond n (prefixKey n s) f ≤ diss n f

/-- **Right-hand one-sided factorization from the left-hand one** (paper
§`sec:oneside`, eq. `eq:onesideD`): pure reverse–complement symmetry, no new
hypothesis.

The hypothesis is the left-hand factorization *at the same `n`*. -/
theorem oneSided_factorization_right_of (n : ℕ)
    (hCGM : ∀ g : DyckWordN n → ℝ, (∀ x, 0 < g x) →
      ∑ s ∈ Finset.range n, entCond n (prefixKey n s) g ≤ diss n g)
    (f : DyckWordN n → ℝ) (hf : ∀ x, 0 < f x) :
    ∑ s ∈ Finset.range n, entCond n (suffixKey n s) f ≤ diss n f := by
  have h := hCGM (fun x => f (rcDyck n x)) (fun x => hf _)
  rw [diss_rcDyck] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun s _ => ?_
  refine entCond_transport n (rcEquiv n) (suffixKey n s) (prefixKey n s)
    (fun x => suffixKey_eq_prefixKey_rcDyck n s x) f (fun x => f (rcDyck n x))
    (fun x => ?_)
  show f x = f (rcDyck n (rcDyck n x))
  rw [rcDyck_rcDyck]

/-- Global form: the right-hand factorization holds for every `n` as soon as
the left-hand one does. -/
theorem oneSided_factorization_right_of_CGM (hCGM : CGMFactorization)
    (n : ℕ) (f : DyckWordN n → ℝ) (hf : ∀ x, 0 < f x) :
    ∑ s ∈ Finset.range n, entCond n (suffixKey n s) f ≤ diss n f :=
  oneSided_factorization_right_of n (hCGM n) f hf

/-! ## §5  The prefix filtration is increasing

`prefixKey n s` refines `prefixKey n r` for `r ≤ s`: knowing the prefix
through the `s`-th up-step determines the prefix through the `r`-th. -/

lemma prefLen_mono_level (n : ℕ) (x : DyckWordN n) {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ n) :
    prefLen n r x.1 ≤ prefLen n s x.1 := by
  refine Nat.sInf_le ?_
  show r ≤ upCount n x.1 (prefLen n s x.1)
  exact le_trans hrs (prefLen_spec n s x.1 (up_avail n s x hs))

/-- **Refinement of the prefix filtration.** -/
theorem prefixKey_refine (n : ℕ) {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ n)
    (x y : DyckWordN n) (h : prefixKey n s x = prefixKey n s y) :
    prefixKey n r x = prefixKey n r y := by
  have hr : r ≤ n := le_trans hrs hs
  have hLx2n : prefLen n s x.1 ≤ 2 * n := prefLen_le_length n s x hs
  have hpt : ∀ i : Fin (2 * n), (i : ℕ) < prefLen n s x.1 → y.1 i = x.1 i :=
    (take_ofFn_eq_iff n _ y.1 x.1 hLx2n).mp ((prefixKey_eq_iff n s x y hs).mp h.symm)
  have hrx : prefLen n r x.1 ≤ prefLen n s x.1 := prefLen_mono_level n x hrs hs
  have h1 : prefLen n r y.1 ≤ prefLen n r x.1 := by
    refine Nat.sInf_le ?_
    show r ≤ upCount n y.1 (prefLen n r x.1)
    rw [upCount_congr n y.1 x.1 (prefLen n r x.1) (fun i hi => hpt i (by omega))]
    exact prefLen_spec n r x.1 (up_avail n r x hr)
  have h2 : prefLen n r x.1 ≤ prefLen n r y.1 := by
    refine Nat.sInf_le ?_
    show r ≤ upCount n x.1 (prefLen n r y.1)
    rw [← upCount_congr n y.1 x.1 (prefLen n r y.1) (fun i hi => hpt i (by omega))]
    exact prefLen_spec n r y.1 (up_avail n r y hr)
  refine ((prefixKey_eq_iff n r x y hr).mpr ?_).symm
  refine (take_ofFn_eq_iff n (prefLen n r x.1) y.1 x.1 (by omega)).mpr ?_
  intro i hi
  exact hpt i (by omega)

/-- The same for the suffix filtration, by reverse–complement transport. -/
theorem suffixKey_refine (n : ℕ) {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ n)
    (x y : DyckWordN n) (h : suffixKey n s x = suffixKey n s y) :
    suffixKey n r x = suffixKey n r y := by
  rw [suffixKey_eq_prefixKey_rcDyck, suffixKey_eq_prefixKey_rcDyck] at h ⊢
  exact prefixKey_refine n hrs hs _ _ h

/-! ## §6  Chain rule for the residual entropy

`R_key(f) = H(f) − H(E[f|key])` (paper eq. `eq:residual`). -/

lemma sum_by_key' (n : ℕ) (key : DyckWordN n → κ) (F : DyckWordN n → ℝ) :
    ∑ x : DyckWordN n, F x
      = ∑ k ∈ univ.image key, ∑ x ∈ univ.filter (fun y => key y = k), F x :=
  (Finset.sum_fiberwise_of_maps_to
    (fun x _ => Finset.mem_image_of_mem key (Finset.mem_univ x)) F).symm

lemma entCond_eq (n : ℕ) (key : DyckWordN n → κ) (f : DyckWordN n → ℝ) :
    entCond n key f
      = ((∑ x, f x * Real.log (f x))
          - ∑ x, condAvg n key f x * Real.log (condAvg n key f x))
        / (Fintype.card (DyckWordN n) : ℝ) := by
  classical
  rw [sum_by_key' n key (fun x => f x * Real.log (f x)),
    sum_by_key' n key (fun x => condAvg n key f x * Real.log (condAvg n key f x)),
    ← Finset.sum_sub_distrib, Finset.sum_div]
  unfold entCond
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨z, -, hz⟩ := Finset.mem_image.mp hk
  have hne : (univ.filter fun y => key y = k).Nonempty :=
    ⟨z, by rw [mem_filter]; exact ⟨mem_univ z, hz⟩⟩
  have hc : (0 : ℝ) < ((univ.filter fun y => key y = k).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hne
  have hconst : ∀ x ∈ univ.filter (fun y => key y = k),
      condAvg n key f x * Real.log (condAvg n key f x)
        = avgOn n (univ.filter fun y => key y = k) f *
          Real.log (avgOn n (univ.filter fun y => key y = k) f) := by
    intro x hx
    rw [mem_filter] at hx
    simp only [condAvg, hx.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  simp only [entOn, avgOn]
  field_simp

/-- **Chain rule** (paper eq. `eq:residual`). -/
theorem entCond_eq_sub (n : ℕ) (key : DyckWordN n → κ) (f : DyckWordN n → ℝ) :
    entCond n key f = ent n f - ent n (condAvg n key f) := by
  have hM : (0 : ℝ) < ((univ : Finset (DyckWordN n)).card : ℝ) := by
    have hcardpos : 0 < Fintype.card (DyckWordN n) :=
      Fintype.card_pos_iff.mpr ⟨⟨fun i => decide ((i : ℕ) < n), mountain_isDyck n⟩⟩
    rw [Finset.card_univ]
    exact_mod_cast hcardpos
  rw [entCond_eq]
  simp only [ent, entOn, avgOn, Finset.card_univ]
  rw [sum_condAvg]
  ring

/-- The residual entropy is nonnegative. -/
lemma entCond_nonneg (n : ℕ) (key : DyckWordN n → κ) (f : DyckWordN n → ℝ)
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ entCond n key f := by
  rw [entCond_eq_sub]
  have := ent_condAvg_le n key f hf
  linarith

/-! ## §7  Monotonicity of the residual entropy under refinement -/

variable {κ' : Type*} [DecidableEq κ']

lemma sum_condAvg_fiber (n : ℕ) (key2 : DyckWordN n → κ') (f : DyckWordN n → ℝ)
    (z : DyckWordN n) :
    ∑ y ∈ univ.filter (fun y => key2 y = key2 z), condAvg n key2 f y
      = ∑ y ∈ univ.filter (fun y => key2 y = key2 z), f y := by
  have hconst : ∀ y ∈ univ.filter (fun y => key2 y = key2 z),
      condAvg n key2 f y = avgOn n (univ.filter fun w => key2 w = key2 z) f := by
    intro y hy
    rw [mem_filter] at hy
    simp only [condAvg, hy.2]
  have hne : (univ.filter fun w => key2 w = key2 z).Nonempty :=
    ⟨z, by rw [mem_filter]; exact ⟨mem_univ z, rfl⟩⟩
  have hpos : (0 : ℝ) < ((univ.filter fun w => key2 w = key2 z).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hne
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, avgOn]
  field_simp

/-- **Tower property**, summed form: over a coarse fibre, conditioning on a
finer key preserves the total mass. -/
lemma sum_condAvg_on_set (n : ℕ) (key1 : DyckWordN n → κ) (key2 : DyckWordN n → κ')
    (href : ∀ x y, key2 x = key2 y → key1 x = key1 y) (f : DyckWordN n → ℝ)
    (x : DyckWordN n) :
    ∑ y ∈ univ.filter (fun y => key1 y = key1 x), condAvg n key2 f y
      = ∑ y ∈ univ.filter (fun y => key1 y = key1 x), f y := by
  classical
  set A := univ.filter (fun y => key1 y = key1 x) with hA
  have hmap : ∀ y ∈ A, key2 y ∈ A.image key2 := fun y hy =>
    Finset.mem_image_of_mem key2 hy
  rw [← Finset.sum_fiberwise_of_maps_to hmap (condAvg n key2 f),
    ← Finset.sum_fiberwise_of_maps_to hmap f]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨z, hzA, hzk⟩ := Finset.mem_image.mp hk
  have hz1 : key1 z = key1 x := by
    have := hzA
    rw [hA, mem_filter] at this
    exact this.2
  subst hzk
  have hfil : A.filter (fun y => key2 y = key2 z)
      = univ.filter (fun y => key2 y = key2 z) := by
    ext y
    simp only [hA, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨-, h2⟩; exact h2
    · intro h2; exact ⟨by rw [← hz1]; exact href y z h2, h2⟩
  rw [hfil]
  exact sum_condAvg_fiber n key2 f z

/-- **Tower property**: `E[E[f | key₂] | key₁] = E[f | key₁]` when `key₂`
refines `key₁`. -/
theorem condAvg_condAvg (n : ℕ) (key1 : DyckWordN n → κ) (key2 : DyckWordN n → κ')
    (href : ∀ x y, key2 x = key2 y → key1 x = key1 y) (f : DyckWordN n → ℝ) :
    condAvg n key1 (condAvg n key2 f) = condAvg n key1 f := by
  funext x
  show avgOn n (univ.filter fun y => key1 y = key1 x) (condAvg n key2 f)
      = avgOn n (univ.filter fun y => key1 y = key1 x) f
  unfold avgOn
  rw [sum_condAvg_on_set n key1 key2 href f x]

/-- **The residual entropy decreases when the key is refined.** -/
theorem entCond_mono (n : ℕ) (key1 : DyckWordN n → κ) (key2 : DyckWordN n → κ')
    (href : ∀ x y, key2 x = key2 y → key1 x = key1 y)
    (f : DyckWordN n → ℝ) (hf : ∀ x, 0 < f x) :
    entCond n key2 f ≤ entCond n key1 f := by
  rw [entCond_eq_sub, entCond_eq_sub]
  have h := ent_condAvg_le n key1 (condAvg n key2 f)
    (fun x => (condAvg_pos n key2 f hf x).le)
  rw [condAvg_condAvg n key1 key2 href f] at h
  linarith

/-! ## §8  Elementary bounds on `psi`, `diss` and `ent` -/

lemma psi_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 ≤ psi a b := by
  unfold psi
  rcases le_total a b with h | h
  · have hl : Real.log a ≤ Real.log b := Real.log_le_log ha h
    nlinarith
  · have hl : Real.log b ≤ Real.log a := Real.log_le_log hb h
    nlinarith

/-- The entropy dissipation of a positive function is nonnegative. -/
theorem diss_nonneg (n : ℕ) (f : DyckWordN n → ℝ) (hf : ∀ x, 0 < f x) :
    0 ≤ diss n f := by
  classical
  unfold diss
  refine div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_) ?_
  · by_cases h : Adj n x y
    · simp only [h, if_true]
      exact psi_nonneg (hf x) (hf y)
    · simp only [h, if_false]
      exact le_rfl
  · positivity

lemma card_le_pow (n : ℕ) : Fintype.card (DyckWordN n) ≤ 2 ^ (2 * n) := by
  have h1 : Fintype.card (DyckWordN n) ≤ Fintype.card (Fin (2 * n) → Bool) :=
    Fintype.card_le_of_injective (fun x : DyckWordN n => x.1) Subtype.val_injective
  simpa using h1

/-- A density has entropy at most `log|Ω| ≤ 2n·log 2`. -/
theorem ent_le (n : ℕ) (f : DyckWordN n → ℝ) (hf : ∀ x, 0 < f x)
    (hnorm : avgOn n univ f = 1) :
    ent n f ≤ 2 * (n : ℝ) * Real.log 2 := by
  classical
  have hcardpos : 0 < Fintype.card (DyckWordN n) :=
    Fintype.card_pos_iff.mpr ⟨⟨fun i => decide ((i : ℕ) < n), mountain_isDyck n⟩⟩
  have hM : (0 : ℝ) < ((univ : Finset (DyckWordN n)).card : ℝ) := by
    rw [Finset.card_univ]; exact_mod_cast hcardpos
  have hsum : ∑ x, f x = ((univ : Finset (DyckWordN n)).card : ℝ) := by
    have : (∑ x, f x) / ((univ : Finset (DyckWordN n)).card : ℝ) = 1 := hnorm
    field_simp at this
    exact this
  have hlogM : Real.log ((univ : Finset (DyckWordN n)).card : ℝ) ≤ 2 * (n : ℝ) * Real.log 2 := by
    have h2 : ((univ : Finset (DyckWordN n)).card : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
      rw [Finset.card_univ]
      exact_mod_cast card_le_pow n
    calc Real.log ((univ : Finset (DyckWordN n)).card : ℝ)
        ≤ Real.log ((2 : ℝ) ^ (2 * n)) := Real.log_le_log hM h2
      _ = 2 * (n : ℝ) * Real.log 2 := by
          rw [Real.log_pow]; push_cast; ring
  have hpt : ∀ x : DyckWordN n, f x * Real.log (f x)
      ≤ f x * Real.log ((univ : Finset (DyckWordN n)).card : ℝ) := by
    intro x
    have hle : f x ≤ ((univ : Finset (DyckWordN n)).card : ℝ) := by
      rw [← hsum]
      exact Finset.single_le_sum (fun y _ => (hf y).le) (mem_univ x)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (hf x) hle) (hf x).le
  have hS : ∑ x, f x * Real.log (f x)
      ≤ ((univ : Finset (DyckWordN n)).card : ℝ) *
        Real.log ((univ : Finset (DyckWordN n)).card : ℝ) := by
    calc ∑ x, f x * Real.log (f x)
        ≤ ∑ x : DyckWordN n, f x * Real.log ((univ : Finset (DyckWordN n)).card : ℝ) :=
          Finset.sum_le_sum fun x _ => hpt x
      _ = ((univ : Finset (DyckWordN n)).card : ℝ) *
            Real.log ((univ : Finset (DyckWordN n)).card : ℝ) := by
          rw [← Finset.sum_mul, hsum]
  have hent : ent n f = (∑ x, f x * Real.log (f x)) /
      ((univ : Finset (DyckWordN n)).card : ℝ) := by
    unfold ent entOn
    rw [hnorm, Real.log_one, mul_zero, sub_zero]
    simp only [avgOn]
  rw [hent, div_le_iff₀ hM]
  nlinarith [hS, hlogM, hM]

/-! ## §9  The defective modified log-Sobolev inequality (paper `prop:mlsi`) -/

/-- Paper eq. `eq:twosided`, one side: a nonincreasing family of residual
entropies has `∑_{s<n} R_s ≥ (m+1) R_m`. -/
lemma card_mul_le_sum_entCond (n m : ℕ) (hm : m < n) (key : ℕ → DyckWordN n → κ)
    (f : DyckWordN n → ℝ) (hf : ∀ x, 0 < f x)
    (hmono : ∀ s, s ≤ m → entCond n (key m) f ≤ entCond n (key s) f) :
    ((m : ℝ) + 1) * entCond n (key m) f
      ≤ ∑ s ∈ Finset.range n, entCond n (key s) f := by
  have hsub : Finset.range (m + 1) ⊆ Finset.range n := by
    intro s hs
    rw [Finset.mem_range] at hs ⊢
    omega
  have h1 : ∑ s ∈ Finset.range (m + 1), entCond n (key s) f
      ≤ ∑ s ∈ Finset.range n, entCond n (key s) f :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun s _ _ => entCond_nonneg n (key s) f (fun x => (hf x).le))
  have h2 := Finset.card_nsmul_le_sum (Finset.range (m + 1))
    (fun s => entCond n (key s) f) (entCond n (key m) f)
    (fun s hs => hmono s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)))
  rw [Finset.card_range, nsmul_eq_mul] at h2
  push_cast at h2
  linarith

/-- **Defective MLSI, the large-`n` core.**  Hypotheses: the left-hand
one-sided factorization at `n` (`eq:oneside`, proved from CGM) and the two-ended
entropy bound at `n` (`eq:twoended`). -/
theorem defective_MLSI_core (n : ℕ) (hn : 16 ≤ n) (Cte : ℝ) (hCte : 0 < Cte)
    (hCGM : ∀ g : DyckWordN n → ℝ, (∀ x, 0 < g x) →
      ∑ s ∈ Finset.range n, entCond n (prefixKey n s) g ≤ diss n g)
    (f : DyckWordN n → ℝ) (hf : ∀ x, 0 < f x)
    (hte : ent n (condAvg n (prefixKey n (n / 8)) f)
        + ent n (condAvg n (suffixKey n (n / 8)) f)
      ≤ 3 / 2 * ent n f + Cte * Real.log (Real.exp 1 * n)) :
    (n : ℝ) / 32 * ent n f - Cte / 16 * n * Real.log (Real.exp 1 * n) ≤ diss n f := by
  set m := n / 8 with hmdef
  have hmn : m < n := by omega
  have hmle : m ≤ n := by omega
  set L := Real.log (Real.exp 1 * (n : ℝ)) with hLdef
  have hL1 : 1 ≤ L := one_le_log_en n (by omega)
  -- the two one-sided sums
  have hU : ((m : ℝ) + 1) * entCond n (prefixKey n m) f ≤ diss n f := by
    refine le_trans (card_mul_le_sum_entCond n m hmn (fun s => prefixKey n s) f hf ?_)
      (hCGM f hf)
    intro s hs
    exact entCond_mono n (prefixKey n s) (prefixKey n m)
      (fun x y h => prefixKey_refine n hs hmle x y h) f hf
  have hD : ((m : ℝ) + 1) * entCond n (suffixKey n m) f ≤ diss n f := by
    refine le_trans (card_mul_le_sum_entCond n m hmn (fun s => suffixKey n s) f hf ?_)
      (oneSided_factorization_right_of n hCGM f hf)
    intro s hs
    exact entCond_mono n (suffixKey n s) (suffixKey n m)
      (fun x y h => suffixKey_refine n hs hmle x y h) f hf
  -- the residual entropies, via the chain rule
  have hRU : entCond n (prefixKey n m) f = ent n f - ent n (condAvg n (prefixKey n m) f) :=
    entCond_eq_sub n _ f
  have hRD : entCond n (suffixKey n m) f = ent n f - ent n (condAvg n (suffixKey n m) f) :=
    entCond_eq_sub n _ f
  set T := entCond n (prefixKey n m) f + entCond n (suffixKey n m) f with hT
  have hT0 : 0 ≤ T := by
    have h1 := entCond_nonneg n (prefixKey n m) f (fun x => (hf x).le)
    have h2 := entCond_nonneg n (suffixKey n m) f (fun x => (hf x).le)
    simp only [hT]
    linarith
  have hTlow : ent n f / 2 - Cte * L ≤ T := by
    simp only [hT, hRU, hRD]
    linarith [hte]
  have hm8 : (n : ℝ) / 8 ≤ (m : ℝ) + 1 := by
    have h8 : n < 8 * (m + 1) := by omega
    have : (n : ℝ) < 8 * ((m : ℝ) + 1) := by exact_mod_cast h8
    linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hkey : (n : ℝ) / 8 * (ent n f / 2 - Cte * L) ≤ 2 * diss n f := by
    have hsum : ((m : ℝ) + 1) * T ≤ 2 * diss n f := by
      simp only [hT, mul_add]
      linarith [hU, hD]
    rcases le_or_gt 0 (ent n f / 2 - Cte * L) with hcase | hcase
    · nlinarith [hsum, hTlow, hm8, hT0]
    · nlinarith [hsum, hT0, hnpos]
  nlinarith [hkey, hnpos]

/-- **Defective MLSI** (paper Proposition `prop:mlsi`), with the one-sided
factorization `CGMFactorization` as its only hypothesis.

Everything else it uses is proved in this development: the two-ended
entropy bound `DyckCert.twoEnded_entropy_bound` (`Dyckcert/TowardsUpperBound/Marginals.lean`),
the reverse–complement symmetry of §1–§4 above, the chain rule §6, and the
monotonicity of the residual entropies §5–§7. -/
theorem defective_MLSI_of (hCGM : CGMFactorization) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ f : DyckWordN n → ℝ,
      (∀ x, 0 < f x) → avgOn n univ f = 1 →
      (n : ℝ) / 32 * ent n f - C * n * Real.log (Real.exp 1 * n) ≤ diss n f := by
  obtain ⟨Cte, hCte0, hte⟩ := twoEnded_entropy_bound
  refine ⟨Cte / 16 + 1, by linarith, ?_⟩
  intro n hn f hf hnorm
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL1 : 1 ≤ Real.log (Real.exp 1 * (n : ℝ)) := one_le_log_en n hn
  by_cases hbig : 16 ≤ n
  · have hcore := defective_MLSI_core n hbig Cte hCte0 (hCGM n) f hf
      (hte n hbig f hf hnorm)
    have hnL : 0 ≤ (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) := by nlinarith
    nlinarith [hcore, hnL, hCte0]
  · have hd := diss_nonneg n f hf
    have hent := ent_le n f hf hnorm
    have hn15 : (n : ℝ) ≤ 15 := by
      have : n ≤ 15 := by omega
      exact_mod_cast this
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h1 : ent n f ≤ 2 * (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hlog2 (by linarith : (0 : ℝ) ≤ 2 * (n : ℝ))
      linarith [hent]
    have h2 : (n : ℝ) / 32 * ent n f ≤ (n : ℝ) := by
      have hA : (n : ℝ) / 32 * ent n f ≤ (n : ℝ) / 32 * (2 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      nlinarith [hA, hn15, hn2]
    have hc : (1 : ℝ) ≤ Cte / 16 + 1 := by linarith
    have hprod : (1 : ℝ) * 1 ≤ (Cte / 16 + 1) * Real.log (Real.exp 1 * (n : ℝ)) :=
      mul_le_mul hc hL1 (by norm_num) (by linarith)
    have h3 : (n : ℝ) ≤ (Cte / 16 + 1) * (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) := by
      nlinarith [hprod, hn2]
    linarith

/-! ## §10  The discrete-time conclusion (paper §`sec:mixing`–§`sec:disc`)

The analytic steps of paper §`sec:mixing` and §`sec:disc` are proved in other
files:

* the dissipation identity `−(d/dt)H(f_t) = D_n(f_t)/N_n` (`eq:dissipation`):
  `SectionTwelve.hasDerivAt_ent_contDens`, and from any probability law
  `PointMass.hasDerivAt_ent_contDens_of_prob`;
* the entropy decay to `H(f_{T₁}) ≤ A log(en)` with `T₁ ≤ Cn log(en)` (`eq:T1`):
  `SectionTwelve.ent_le_after_time`, `PaperSteps.T1_of_CGM`;
* the warm start by truncation (`eq:K`–`eq:chi2`): `DyckCert.warm_start_truncation`
  (`Dyckcert/UpperBound/UpperInternal.lean`) and `WarmStart.warmStart_K_chi2`;
* the `χ²`-contraction at rate `λ_n = gap(L_n)/N_n`:
  `SectionTwelve.chiSq_contraction`, `WarmStart.chiSq_contraction_lambdaN`;
* the uniform laziness `1 − P_n(x,x) < 1/2` (`eq:lazy`), used to write
  `P_n = (I+Q_n)/2`: `DyckCert.lazy_lt_half`, `DyckCert.half_lt_P_self`;
* the comparison of the `1/2`-lazy discrete chain with the continuous-time chain:
  `lazyContinuousComparison` (`Dyckcert/Core.lean`), from LPW Theorem 20.3(ii)
  (`LPW.thm20_3_ii`) and the quantitative LPW Lemma 20.4 (`LPW.etaSmall`).

The assembly is `SectionTwelveAssembly.mixing_upper_of_gap`
(`Dyckcert/UpperBound/MixingOfGap.lean`).  This section proves the monotonicity of
total variation used at the last step. -/

/-! ## §10a  Total variation is nonincreasing along the chain

Paper §`sec:mixing` uses this at the last step ("total-variation distance is
nonincreasing under `S_{T_2}`"). -/

lemma tvDist_stepDist_le (n : ℕ) (hn : 1 ≤ n) (μ ν : DyckWordN n → ℚ) :
    tvDist n (stepDist n μ) (stepDist n ν) ≤ tvDist n μ ν := by
  have h1 : ∀ y : DyckWordN n, |stepDist n μ y - stepDist n ν y|
      ≤ ∑ x, |μ x - ν x| * P n x y := by
    intro y
    have he : stepDist n μ y - stepDist n ν y = ∑ x, (μ x - ν x) * P n x y := by
      unfold stepDist
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [he]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul, abs_of_nonneg (P_nonneg n x y)]
  have key : ∑ y, |stepDist n μ y - stepDist n ν y| ≤ ∑ y, |μ y - ν y| := by
    calc ∑ y, |stepDist n μ y - stepDist n ν y|
        ≤ ∑ y, ∑ x, |μ x - ν x| * P n x y := Finset.sum_le_sum fun y _ => h1 y
      _ = ∑ x, |μ x - ν x| * ∑ y, P n x y := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
      _ = ∑ y, |μ y - ν y| :=
          Finset.sum_congr rfl fun x _ => by rw [sum_P_eq_one_rat n hn x, mul_one]
  unfold tvDist
  linarith

/-- Iterated form: the chain is a contraction for total variation. -/
theorem tvDist_dist_le (n : ℕ) (hn : 1 ≤ n) (μ ν : DyckWordN n → ℚ) (t : ℕ) :
    tvDist n (dist n μ t) (dist n ν t) ≤ tvDist n μ ν := by
  induction t with
  | zero => exact le_of_eq rfl
  | succ t ih =>
      have hμ : dist n μ (t + 1) = stepDist n (dist n μ t) := by
        unfold dist
        rw [Function.iterate_succ_apply']
      have hν : dist n ν (t + 1) = stepDist n (dist n ν t) := by
        unfold dist
        rw [Function.iterate_succ_apply']
      rw [hμ, hν]
      exact le_trans (tvDist_stepDist_le n hn _ _) ih

end UpperAssembly
end DyckCert
