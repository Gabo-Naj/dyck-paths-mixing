/-
Shared finite toolkit for the paper (uniform-measure averages, entropy, the
adjacency relation `Adj`, prefix/suffix reveal keys, clone involutions).
Definitions and elementary lemmas only.
-/
import Dyckcert.Setup.Skeleton
import Dyckcert.Setup.Raising
import Dyckcert.LowerBound.Drift
import Dyckcert.LowerBound.StationaryTail
import Dyckcert.LowerBound.Concentration
namespace DyckCert

open Finset

variable (n : ℕ)

/-! ## Shared finite-entropy toolkit (uniform base measure) -/

/-- Average over a finset. -/
noncomputable def avgOn (C : Finset (DyckWordN n)) (f : DyckWordN n → ℝ) : ℝ :=
  (∑ x ∈ C, f x) / C.card

/-- Entropy of `f ≥ 0` w.r.t. the uniform measure on `C`. -/
noncomputable def entOn (C : Finset (DyckWordN n)) (f : DyckWordN n → ℝ) : ℝ :=
  avgOn n C (fun x => f x * Real.log (f x)) -
    avgOn n C f * Real.log (avgOn n C f)

/-- Global entropy. -/
noncomputable def ent (f : DyckWordN n → ℝ) : ℝ := entOn n univ f

/-- `Ψ(a,b) = (a−b)(log a − log b)`. -/
noncomputable def psi (a b : ℝ) : ℝ := (a - b) * (Real.log a - Real.log b)

/-- Adjacency: distinct words joined by a legal transposition. -/
def Adj (x y : DyckWordN n) : Prop :=
  x ≠ y ∧ ∃ i j, i < j ∧ step n x i j = y

instance : DecidableRel (Adj n) := fun _ _ => by unfold Adj; infer_instance

/-- Entropy dissipation `D_n(f) = (1/M) Σ_edges Ψ(f x, f y)`. -/
noncomputable def diss (f : DyckWordN n → ℝ) : ℝ :=
  (∑ x, ∑ y, if Adj n x y then psi (f x) (f y) else 0) /
    (2 * Fintype.card (DyckWordN n))

/-- Conditional (residual) entropy w.r.t. the partition induced by `key`. -/
noncomputable def entCond {κ : Type*} [DecidableEq κ]
    (key : DyckWordN n → κ) (f : DyckWordN n → ℝ) : ℝ :=
  ∑ k ∈ univ.image key,
    ((univ.filter fun x => key x = k).card : ℝ) / Fintype.card (DyckWordN n) *
      entOn n (univ.filter fun x => key x = k) f

/-! ## Lower bound (paper §`sec:lower`) -/

/-- Midpoint height. -/
def midHeight (x : DyckWordN n) : ℤ := height n x.1 n

/-- Expected midpoint height after one step (as a rational average). -/
noncomputable def expMidHeight (x : DyckWordN n) : ℝ :=
  ∑ y, (P n x y : ℝ) * midHeight n y

/-- **Drift lemma** (paper Lemma `lem:drift`):
`E[H_{t+1} | X_t] ≥ (1 − 2/(2n−1)) H_t`. -/
theorem drift (hn : 2 ≤ n) (x : DyckWordN n) :
    (1 - 2 / (2 * (n : ℝ) - 1)) * midHeight n x ≤ expMidHeight n x := by
  simpa only [midHeight, expMidHeight] using drift_height n hn x

/-- **Stationary midpoint tail** (paper Lemma `lem:statheight`, weaker form):
`π(H ≥ L) ≤ (n+1)²e^{−L²/16n}`.

This weaker form is the one the lower-bound assembly uses. The paper's exact form
`(n+1)·exp(−L²/(2n))` is `stationary_midHeight_tail_exact`
(`Dyckcert/LowerBound/StatHeightExact.lean`). The proof here is via
`stationary_height_tail` in `Dyckcert/LowerBound/StationaryTail.lean`. -/
theorem stationary_midHeight_tail (L : ℝ) (hL : 0 ≤ L) (hn : 1 ≤ n) :
    ((univ.filter fun x => L ≤ (midHeight n x : ℝ)).card : ℝ) /
        Fintype.card (DyckWordN n) ≤
      (n + 1) ^ 2 * Real.exp (-(L ^ 2) / (16 * n)) := by
  simpa only [midHeight] using stationary_height_tail n L hL hn

/-- **Concentration** (paper Lemma `lem:azuma`, which applies Azuma to `ρ^{−t}H_t`):
starting from the mountain, `P[H_t ≤ (n/2)ρ^t] ≤ exp(−nρ^{2t}/128)`.

Proved measure-free by an exponential-moment
(Chernoff) induction over the transition matrix in
`Dyckcert/LowerBound/Concentration.lean` (`concentration_height`), with `λ = ρ^t/32`. -/
theorem drift_concentration (hn : 2 ≤ n) (x₀ : DyckWordN n)
    (hx₀ : midHeight n x₀ = n) (t : ℕ) (ht : 1 ≤ t) :
    (∑ y ∈ univ.filter
        (fun y => (midHeight n y : ℝ) ≤ n / 2 * (1 - 2 / (2 * (n:ℝ) - 1)) ^ t),
        (dist n (delta n x₀) t y : ℝ)) ≤
      Real.exp (-(n * (1 - 2 / (2 * (n:ℝ) - 1)) ^ (2 * t)) / 128) := by
  simpa only [midHeight] using concentration_height n hn x₀ hx₀ t

/-- The mountain `UⁿDⁿ` is Dyck and has midpoint height `n`. -/
theorem mountain_exists (hn : 1 ≤ n) :
    ∃ x₀ : DyckWordN n, midHeight n x₀ = n := by
  simpa only [midHeight] using mountain_exists' n hn

/-! ## Upper bound, entropy machinery (paper §`sec:cliques`–§`sec:oneside`) -/

/-- Pointwise nonnegativity of `φ_c(u) = u log u − u log c − u + c` for
`c > 0`, `u ≥ 0` (with the `Real.log 0 = 0` junk value at `u = 0`). -/
private lemma phi_nonneg {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) :
    0 ≤ u * Real.log u - u * Real.log c - u + c := by
  rcases eq_or_lt_of_le hu with rfl | hu'
  · simpa using hc.le
  · have h := Real.log_le_sub_one_of_pos (div_pos hc hu')
    rw [Real.log_div hc.ne' hu'.ne'] at h
    have h2 : u * (Real.log c - Real.log u) ≤ u * (c / u - 1) :=
      mul_le_mul_of_nonneg_left h hu'.le
    have h3 : u * (c / u - 1) = c - u := by
      field_simp
    linarith [h2, h3]

/-- Expansion of `∑_{x∈A} φ_c(f x)` into the four elementary sums. -/
private lemma sum_phi_expand (A : Finset (DyckWordN n)) (f : DyckWordN n → ℝ) (c : ℝ) :
    ∑ x ∈ A, (f x * Real.log (f x) - f x * Real.log c - f x + c)
      = (∑ x ∈ A, f x * Real.log (f x)) - (∑ x ∈ A, f x) * Real.log c
        - (∑ x ∈ A, f x) + (A.card : ℝ) * c := by
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]

/-- At `c = avgOn A f` the `φ`-sum computes the (rescaled) entropy exactly. -/
private lemma card_mul_entOn_eq_sum_phi (A : Finset (DyckWordN n)) (hA : A.Nonempty)
    (f : DyckWordN n → ℝ) :
    (A.card : ℝ) * entOn n A f
      = ∑ x ∈ A, (f x * Real.log (f x) - f x * Real.log (avgOn n A f) - f x
          + avgOn n A f) := by
  have hd : (0 : ℝ) < A.card := by exact_mod_cast A.card_pos.mpr hA
  rw [sum_phi_expand]
  simp only [entOn, avgOn]
  field_simp
  ring

/-- For every `c > 0` the `φ_c`-sum dominates the (rescaled) entropy. -/
private lemma card_mul_entOn_le_sum_phi (A : Finset (DyckWordN n)) (f : DyckWordN n → ℝ)
    (hf : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 < c) :
    (A.card : ℝ) * entOn n A f
      ≤ ∑ x ∈ A, (f x * Real.log (f x) - f x * Real.log c - f x + c) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · have hd : (0 : ℝ) < A.card := by exact_mod_cast A.card_pos.mpr hA
    have hG : (0 : ℝ) ≤ ∑ x ∈ A, f x := Finset.sum_nonneg fun x _ => hf x
    have havg : (A.card : ℝ) * avgOn n A f = ∑ x ∈ A, f x := by
      simp only [avgOn]
      field_simp
    rw [card_mul_entOn_eq_sum_phi n A hA f, sum_phi_expand n A f (avgOn n A f),
      sum_phi_expand n A f c]
    rcases eq_or_lt_of_le hG with hG0 | hGpos
    · rw [← hG0] at havg ⊢
      rw [havg]
      have hcc : (0 : ℝ) ≤ (A.card : ℝ) * c := by positivity
      simp only [zero_mul, sub_zero, add_zero]
      linarith
    · have ha : (0 : ℝ) < avgOn n A f := by
        simp only [avgOn]
        exact div_pos hGpos hd
      have h := Real.log_le_sub_one_of_pos (div_pos hc ha)
      rw [Real.log_div hc.ne' ha.ne'] at h
      have h2 := mul_le_mul_of_nonneg_left h hGpos.le
      have h3 : (∑ x ∈ A, f x) * (c / avgOn n A f) = (A.card : ℝ) * c := by
        rw [← havg]
        field_simp
      linarith [h2, h3, havg]

/-- **Clique dissipation** (paper Lemma `lem:clique`): pairwise `Ψ`-sum over a clique
dominates `d²` times its conditional entropy.

NOTE: the positivity hypothesis is stated globally (`∀ x, 0 < f x`) rather
than only on the clique `C` as in the paper.  That is a strengthening of the
hypothesis, i.e. this is formally a *weaker* theorem than the paper's; it is
harmless here because every call site supplies a globally positive `f`. -/
theorem clique_dissipation (C : Finset (DyckWordN n)) (f : DyckWordN n → ℝ)
    (hf : ∀ x, 0 < f x) :
    (C.card : ℝ) ^ 2 * entOn n C f ≤
      ∑ x ∈ C, ∑ y ∈ C, psi (f x) (f y) / 2 := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp [entOn, avgOn]
  · have hd : (0 : ℝ) < C.card := by exact_mod_cast C.card_pos.mpr hC
    have hS : (0 : ℝ) < ∑ x ∈ C, f x := Finset.sum_pos (fun x _ => hf x) hC
    have ha : (0 : ℝ) < (∑ x ∈ C, f x) / C.card := div_pos hS hd
    have inner : ∀ x : DyckWordN n, ∑ y ∈ C, psi (f x) (f y)
        = (C.card : ℝ) * (f x * Real.log (f x)) + (∑ y ∈ C, f y * Real.log (f y))
          - f x * (∑ y ∈ C, Real.log (f y)) - (∑ y ∈ C, f y) * Real.log (f x) := by
      intro x
      have hexp : ∀ y ∈ C, psi (f x) (f y)
          = f x * Real.log (f x) + f y * Real.log (f y)
            - f x * Real.log (f y) - f y * Real.log (f x) := by
        intro y _
        simp only [psi]
        ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
        ← Finset.sum_mul]
    have key : ∑ x ∈ C, ∑ y ∈ C, psi (f x) (f y)
        = 2 * ((C.card : ℝ) * (∑ x ∈ C, f x * Real.log (f x))
            - (∑ x ∈ C, f x) * (∑ x ∈ C, Real.log (f x))) := by
      rw [Finset.sum_congr rfl fun x _ => inner x]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
        ← Finset.mul_sum]
      ring
    have lhs_eq : (C.card : ℝ) ^ 2 * entOn n C f
        = (C.card : ℝ) * (∑ x ∈ C, f x * Real.log (f x))
          - (C.card : ℝ) * (∑ x ∈ C, f x) * Real.log ((∑ x ∈ C, f x) / C.card) := by
      simp only [entOn, avgOn]
      field_simp
    have jensen : (∑ x ∈ C, Real.log (f x))
        ≤ (C.card : ℝ) * Real.log ((∑ x ∈ C, f x) / C.card) := by
      have hpt : ∀ x ∈ C, Real.log (f x)
          ≤ Real.log ((∑ x ∈ C, f x) / C.card)
            + (f x / ((∑ x ∈ C, f x) / C.card) - 1) := by
        intro x _
        have h := Real.log_le_sub_one_of_pos (div_pos (hf x) ha)
        rw [Real.log_div (hf x).ne' ha.ne'] at h
        linarith
      have hsum := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
      have hsplit : ∑ x ∈ C, (f x / ((∑ x ∈ C, f x) / C.card) - 1)
          = (∑ x ∈ C, f x) / ((∑ x ∈ C, f x) / C.card) - C.card := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul,
          mul_one]
      have hcancel : (∑ x ∈ C, f x) / ((∑ x ∈ C, f x) / (C.card : ℝ)) = (C.card : ℝ) := by
        field_simp
      rw [hsplit, hcancel] at hsum
      linarith
    have rhs_half : ∑ x ∈ C, ∑ y ∈ C, psi (f x) (f y) / 2
        = (∑ x ∈ C, ∑ y ∈ C, psi (f x) (f y)) / 2 := by
      simp only [← Finset.sum_div]
    rw [rhs_half, key, lhs_eq]
    have hmul := mul_le_mul_of_nonneg_left jensen hS.le
    linarith [hmul]

/-- **Entropy of a subset** (paper Lemma `lem:subset`): `s·Ent_S ≤ d·Ent_C` for `S ⊆ C`.

NOTE: as in `clique_dissipation`, the nonnegativity hypothesis is stated
globally (`∀ x, 0 ≤ f x`) rather than only on the clique `C` as in the paper —
a strengthening of the hypothesis, hence a formally weaker theorem, and
harmless at every call site. -/
theorem entOn_subset (S C : Finset (DyckWordN n)) (hSC : S ⊆ C)
    (f : DyckWordN n → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (S.card : ℝ) * entOn n S f ≤ (C.card : ℝ) * entOn n C f := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · exact le_of_eq (by rw [Finset.subset_empty.mp hSC])
  · have hd : (0 : ℝ) < C.card := by exact_mod_cast C.card_pos.mpr hC
    have hG : (0 : ℝ) ≤ ∑ x ∈ C, f x := Finset.sum_nonneg fun x _ => hf x
    have havg : (0 : ℝ) ≤ avgOn n C f := by
      simp only [avgOn]
      exact div_nonneg hG hd.le
    rcases eq_or_lt_of_le havg with h0 | hpos
    · have hsum0 : ∑ x ∈ C, f x = 0 := by
        have h1 : (∑ x ∈ C, f x) / (C.card : ℝ) = 0 := by
          simpa [avgOn] using h0.symm
        rcases div_eq_zero_iff.mp h1 with h2 | h2
        · exact h2
        · exact absurd h2 hd.ne'
      have hf0 : ∀ x ∈ C, f x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hf x).mp hsum0
      have hzero : ∀ A : Finset (DyckWordN n), A ⊆ C → entOn n A f = 0 := by
        intro A hA
        have h1 : ∑ x ∈ A, f x * Real.log (f x) = 0 :=
          Finset.sum_eq_zero fun x hx => by rw [hf0 x (hA hx)]; ring
        have h2 : ∑ x ∈ A, f x = 0 := Finset.sum_eq_zero fun x hx => hf0 x (hA hx)
        simp [entOn, avgOn, h1, h2]
      rw [hzero S hSC, hzero C (Finset.Subset.refl C)]
      simp
    · calc (S.card : ℝ) * entOn n S f
          ≤ ∑ x ∈ S, (f x * Real.log (f x) - f x * Real.log (avgOn n C f) - f x
              + avgOn n C f) := card_mul_entOn_le_sum_phi n S f hf hpos
        _ ≤ ∑ x ∈ C, (f x * Real.log (f x) - f x * Real.log (avgOn n C f) - f x
              + avgOn n C f) :=
            Finset.sum_le_sum_of_subset_of_nonneg hSC fun x _ _ => phi_nonneg hpos (hf x)
        _ = (C.card : ℝ) * entOn n C f := (card_mul_entOn_eq_sum_phi n C hC f).symm

/-- Rank of position `i` among the up-steps of `x` (1-based). -/
def upRank (x : DyckWordN n) (i : Fin (2 * n)) : ℕ :=
  (univ.filter fun j : Fin (2 * n) => j ≤ i ∧ x.1 j = true).card

/-- Atom key: the set of the first `s` up-step positions (this determines the
exact prefix through the `s`-th up-step). -/
def prefixKey (s : ℕ) (x : DyckWordN n) : Finset (Fin (2 * n)) :=
  univ.filter fun i => x.1 i = true ∧ upRank n x i ≤ s

/-- Reverse–complement on raw words. -/
def rcWord (w : Fin (2 * n) → Bool) : Fin (2 * n) → Bool :=
  fun i => !(w (Fin.rev i))

/-- Suffix atom key (reveal from the right, via reverse–complement). -/
def suffixKey (s : ℕ) (x : DyckWordN n) : Finset (Fin (2 * n)) :=
  univ.filter fun i => rcWord n x.1 i = true ∧
    (univ.filter fun j : Fin (2 * n) => j ≤ i ∧ rcWord n x.1 j = true).card ≤ s

/-! ## Upper bound, two-ended step and MLSI (paper §`sec:bothends`–§`sec:mlsi`) -/

/-- Conditional average given a key. -/
noncomputable def condAvg {κ : Type*} [DecidableEq κ]
    (key : DyckWordN n → κ) (f : DyckWordN n → ℝ) : DyckWordN n → ℝ :=
  fun x => avgOn n (univ.filter fun y => key y = key x) f

/-! ## Spectral gap appendix -/

/-- The clone involution on block `j`: swaps the interior positions
`2j+1` and `2j+2` (0-indexed) when both exist, else the identity. -/
def cloneSwap (j : Fin n) (w : Fin (2 * n) → Bool) : Fin (2 * n) → Bool :=
  if h : 2 * (j : ℕ) + 2 < 2 * n then
    w ∘ Equiv.swap ⟨2 * (j : ℕ) + 1, by omega⟩ ⟨2 * (j : ℕ) + 2, h⟩
  else w

end DyckCert
