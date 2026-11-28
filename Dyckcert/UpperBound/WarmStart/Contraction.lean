/-
Paper §`sec:mixing`, "Completion with a Spectral Bound": eq. `(lambdan)` and the
`L²(π)`-contraction stated right after it,
`χ²(μ S_t ‖ π) ≤ e^{−2 λ_n t} χ²(μ ‖ π)`, `λ_n = gap(L_n)/N_n`, `N_n = n(2n−1)`.

* `chiSq_contraction_of_poincare`: for **any** Poincaré constant `c`
  (`∀ f` mean-zero, `c · ‖f‖² ≤ E(f)`), the factor is `e^{−2 (c/N_n) t}`.
* `gapL n`: the spectral gap of `L_n`, as the Rayleigh-quotient infimum; it is itself a
  Poincaré constant (`gapL_poincare`), and `lambdaN n = gapL n / N_n`.
* `chiSq_contraction_lambdaN`: the contraction with the literal `λ_n`.
* `lambdaN_ge`: eq. `(lambdan)`, `λ_n ≥ (n/3)/(n(2n−1)) = 1/(3(2n−1)) ≥ (1/6)/n`,
  from `DyckCert.gap_lower_n3`.
-/
import Dyckcert.UpperBound.WarmStart.Truncation
import Dyckcert.Core
namespace DyckCert
namespace WarmStart

open Finset
open SectionTwelve

/-! ## The contraction for an arbitrary Poincaré constant -/

/-- **`L²(π)`-contraction for any Poincaré constant `c`.**  If `c ‖f‖² ≤ E(f)` for every
mean-zero `f`, then for every (signed) unit-mass `μ` and `t ≥ 0`,
`χ²(μ S_t ‖ π) ≤ e^{−2 (c/N_n) t} χ²(μ ‖ π)`, `N_n = n(2n−1) = numPairs n`. -/
theorem chiSq_contraction_of_poincare (n : ℕ) (hn : 1 ≤ n) (c : ℝ)
    (hc : ∀ f : DyckWordN n → ℝ, ∑ x, f x = 0 → c * nrm2 n f ≤ dirich n f)
    (μ : DyckWordN n → ℝ) (hsum : ∑ x, μ x = 1) {t : ℝ} (ht : 0 ≤ t) :
    chiSq n (contDist n μ t)
      ≤ Real.exp (-(2 * (c / (numPairs n : ℝ)) * t)) * chiSq n μ := by
  have hM := card_pos_real n
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN := numPairs_real n hn
  have hNpos : (0 : ℝ) < ((numPairs n : ℕ) : ℝ) := by rw [hN]; nlinarith
  have hderiv : ∀ s : ℝ, 0 ≤ s →
      HasDerivAt (fun u : ℝ => ∑ y, (contDens n μ u y - 1) ^ 2)
        ((fun u : ℝ => ∑ y, 2 * (contDens n μ u y - 1)
          * Gen n (contDens n μ u) y) s) s := by
    intro s _
    have hterm : ∀ y : DyckWordN n,
        HasDerivAt (fun u : ℝ => (contDens n μ u y - 1) ^ 2)
          (2 * (contDens n μ s y - 1) * Gen n (contDens n μ s) y) s := by
      intro y
      have hb := (hasDerivAt_contDens n μ s y).sub_const 1
      have h := hb.mul hb
      have e : Gen n (contDens n μ s) y * (contDens n μ s y - 1)
          + (contDens n μ s y - 1) * Gen n (contDens n μ s) y
          = 2 * (contDens n μ s y - 1) * Gen n (contDens n μ s) y := by ring
      rw [e] at h
      have hfun : (fun u : ℝ => (contDens n μ u y - 1) ^ 2)
          = fun u : ℝ => (contDens n μ u y - 1) * (contDens n μ u y - 1) := by
        funext u
        ring
      rw [hfun]
      exact h
    have hs0 := HasDerivAt.sum (fun y (_ : y ∈ (univ : Finset (DyckWordN n))) => hterm y)
    have hfe : (∑ i ∈ (univ : Finset (DyckWordN n)),
          fun u : ℝ => (contDens n μ u i - 1) ^ 2)
        = fun u : ℝ => ∑ y, (contDens n μ u y - 1) ^ 2 := by
      funext u
      rw [Finset.sum_apply]
    rw [hfe] at hs0
    exact hs0
  have hbound : ∀ s : ℝ, 0 ≤ s →
      (fun u : ℝ => ∑ y, 2 * (contDens n μ u y - 1) * Gen n (contDens n μ u) y) s
        ≤ -(2 * (c / (numPairs n : ℝ)))
          * ((fun u : ℝ => ∑ y, (contDens n μ u y - 1) ^ 2) s - 0) := by
    intro s _
    simp only [sub_zero]
    set g : DyckWordN n → ℝ := fun z => contDens n μ s z - 1 with hgdef
    have hg0 : ∑ y, g y = 0 := by
      rw [hgdef, Finset.sum_sub_distrib, contDens_mass n hn μ hsum s, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, sub_self]
    have hGg : ∀ y, Gen n (contDens n μ s) y = Gen n g y := fun y =>
      (Gen_sub_one n hn (contDens n μ s) y).symm
    have hlhs : (∑ y, 2 * (contDens n μ s y - 1) * Gen n (contDens n μ s) y)
        = 2 * ∑ y, Gen n g y * g y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [hGg y, hgdef]; ring
    have hE : dirich n g = (∑ x, ∑ y, if Adj n x y then (g x - g y) ^ 2 else 0) / 2 := by
      unfold dirich
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : Adj n x y
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, zero_div]
    have hcg := hc g hg0
    have hquad : 2 * ∑ y, Gen n g y * g y = -(2 * dirich n g) / ((numPairs n : ℕ) : ℝ) := by
      rw [sum_Gen_mul_self n hn g, sum_P_sq n g, hE]
      ring
    rw [hlhs, hquad]
    have hstep : -(2 * dirich n g) ≤ -(2 * (c * nrm2 n g)) := by linarith
    have hdiv := div_le_div_right_aux hNpos hstep
    have heq : -(2 * (c * nrm2 n g)) / ((numPairs n : ℕ) : ℝ)
        = -(2 * (c / (numPairs n : ℝ))) * ∑ y, (contDens n μ s y - 1) ^ 2 := by
      unfold nrm2
      rw [hgdef]
      field_simp
    linarith [hdiv, heq.le]
  have h := exp_decay_of_deriv_le
    (H := fun u : ℝ => ∑ y, (contDens n μ u y - 1) ^ 2)
    (D := fun u : ℝ => ∑ y, 2 * (contDens n μ u y - 1) * Gen n (contDens n μ u) y)
    (a := 2 * (c / (numPairs n : ℝ))) (K := 0) hderiv hbound ht
  simp only [sub_zero] at h
  have hd0 : ∀ y, contDens n μ 0 y = dens n μ y := fun y => by
    rw [contDens, contDist_zero]; rfl
  have hchi0 : chiSq n μ = (∑ y, (contDens n μ 0 y - 1) ^ 2)
      / (Fintype.card (DyckWordN n) : ℝ) := by
    unfold chiSq
    rw [Finset.sum_congr rfl (fun y _ => by rw [← hd0 y])]
  have hchit : chiSq n (contDist n μ t) = (∑ y, (contDens n μ t y - 1) ^ 2)
      / (Fintype.card (DyckWordN n) : ℝ) := rfl
  rw [hchi0, hchit, mul_div_assoc']
  exact div_le_div_right_aux hM h

/-! ## The spectral gap `gap(L_n)` and `λ_n = gap(L_n)/N_n` -/

/-- **`gap(L_n)`**: the smallest Rayleigh quotient `E(f)/‖f‖²` over nonzero mean-zero `f`
(the smallest nonzero eigenvalue of `L_n`). -/
noncomputable def gapL (n : ℕ) : ℝ :=
  ⨅ f : {f : DyckWordN n → ℝ // ∑ x, f x = 0 ∧ f ≠ 0}, dirich n f.1 / nrm2 n f.1

/-- **`λ_n = gap(L_n)/N_n`**, the spectral gap of the generator `P_n − I = −L_n/N_n`. -/
noncomputable def lambdaN (n : ℕ) : ℝ := gapL n / (numPairs n : ℝ)

lemma nrm2_pos_of_ne (n : ℕ) (f : DyckWordN n → ℝ) (hf : f ≠ 0) : 0 < nrm2 n f := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (funext h)
  have h1 : 0 < f x ^ 2 := by positivity
  have h2 : f x ^ 2 ≤ nrm2 n f :=
    Finset.single_le_sum (f := fun y => f y ^ 2) (fun y _ => sq_nonneg (f y))
      (Finset.mem_univ x)
  linarith

/-- `gap(L_n)` is a Poincaré constant: `gap(L_n) ‖f‖² ≤ E(f)` for mean-zero `f`. -/
theorem gapL_poincare (n : ℕ) (f : DyckWordN n → ℝ) (h0 : ∑ x, f x = 0) :
    gapL n * nrm2 n f ≤ dirich n f := by
  by_cases hf : f = 0
  · have : nrm2 n f = 0 := by subst hf; simp [nrm2]
    rw [this, mul_zero]
    exact dirich_nonneg n f
  · have hpos := nrm2_pos_of_ne n f hf
    have hbdd : BddBelow (Set.range fun g : {f : DyckWordN n → ℝ // ∑ x, f x = 0 ∧ f ≠ 0} =>
        dirich n g.1 / nrm2 n g.1) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨g, rfl⟩
      exact div_nonneg (dirich_nonneg n g.1) (nrm2_nonneg n g.1)
    have hle := ciInf_le hbdd ⟨f, h0, hf⟩
    have : gapL n ≤ dirich n f / nrm2 n f := hle
    rwa [le_div_iff₀ hpos] at this

/-- Any Poincaré constant is at most `gap(L_n)` (when a nonzero mean-zero `f` exists). -/
theorem le_gapL (n : ℕ) (c : ℝ)
    (hc : ∀ f : DyckWordN n → ℝ, ∑ x, f x = 0 → c * nrm2 n f ≤ dirich n f)
    (hne : ∃ f : DyckWordN n → ℝ, (∑ x, f x = 0) ∧ ∃ x, f x ≠ 0) : c ≤ gapL n := by
  obtain ⟨f₀, hf₀, x₀, hx₀⟩ := hne
  haveI : Nonempty {f : DyckWordN n → ℝ // ∑ x, f x = 0 ∧ f ≠ 0} :=
    ⟨⟨f₀, hf₀, fun h => hx₀ (by rw [h]; rfl)⟩⟩
  refine le_ciInf fun g => ?_
  have hpos := nrm2_pos_of_ne n g.1 g.2.2
  rw [le_div_iff₀ hpos]
  exact hc g.1 g.2.1

/-- `gap(L_n) ≥ n/3` for `n ≥ 2` (paper Theorem `thm:gapintro`, via `gap_lower_n3`). -/
theorem gapL_ge_n3 (n : ℕ) (hn : 2 ≤ n) : (n : ℝ) / 3 ≤ gapL n :=
  le_gapL n _ (gap_lower_n3 n hn) (by
    obtain ⟨f, h0, hx, -⟩ := gap_upper_n n hn
    exact ⟨f, h0, hx⟩)

/-- **Paper eq. `(lambdan)`**: `λ_n = gap(L_n)/N_n ≥ (n/3)/(n(2n−1)) = 1/(3(2n−1)) ≥ c/n`
with `c = 1/6`. -/
theorem lambdaN_ge (n : ℕ) (hn : 2 ≤ n) :
    ((n : ℝ) / 3) / ((n : ℝ) * (2 * n - 1)) ≤ lambdaN n ∧
      ((n : ℝ) / 3) / ((n : ℝ) * (2 * n - 1)) = 1 / (3 * (2 * (n : ℝ) - 1)) ∧
      (1 / 6 : ℝ) / n ≤ 1 / (3 * (2 * (n : ℝ) - 1)) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN := numPairs_real n (by omega)
  have hNpos : (0 : ℝ) < (n : ℝ) * (2 * n - 1) := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · unfold lambdaN
    rw [hN]
    exact div_le_div_of_nonneg_right (gapL_ge_n3 n hn) hNpos.le
  · field_simp
  · rw [div_le_div_iff₀ (by linarith) (by nlinarith)]
    nlinarith

/-- **The `L²(π)`-contraction after eq. `(lambdan)`**, with the literal
`λ_n = gap(L_n)/N_n`: `χ²(μ S_t ‖ π) ≤ e^{−2 λ_n t} χ²(μ ‖ π)`. -/
theorem chiSq_contraction_lambdaN (n : ℕ) (hn : 1 ≤ n) (μ : DyckWordN n → ℝ)
    (hsum : ∑ x, μ x = 1) {t : ℝ} (ht : 0 ≤ t) :
    chiSq n (contDist n μ t) ≤ Real.exp (-(2 * lambdaN n * t)) * chiSq n μ :=
  chiSq_contraction_of_poincare n hn (gapL n) (gapL_poincare n) μ hsum ht

/-- The contraction with the explicit rate of eq. `(lambdan)`:
`χ²(μ S_t ‖ π) ≤ e^{−2t/(3(2n−1))} χ²(μ ‖ π)` for `n ≥ 2`. -/
theorem chiSq_contraction_n3 (n : ℕ) (hn : 2 ≤ n) (μ : DyckWordN n → ℝ)
    (hsum : ∑ x, μ x = 1) {t : ℝ} (ht : 0 ≤ t) :
    chiSq n (contDist n μ t)
      ≤ Real.exp (-(2 * (1 / (3 * (2 * (n : ℝ) - 1))) * t)) * chiSq n μ := by
  have h := chiSq_contraction_of_poincare n (by omega) ((n : ℝ) / 3) (gap_lower_n3 n hn) μ
    hsum ht
  have hN := numPairs_real n (by omega)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have e : (n : ℝ) / 3 / (numPairs n : ℝ) = 1 / (3 * (2 * (n : ℝ) - 1)) := by
    rw [hN]
    have : (2 * (n : ℝ) - 1) ≠ 0 := by linarith
    have : (n : ℝ) ≠ 0 := by linarith
    field_simp
  rw [e] at h
  exact h

end WarmStart
end DyckCert
