/-
Paper §`sec:mixing` ("Continuous time: entropy decay"), eq. `dissipation`
and eq. `H0`, directly from a point mass (or any initial probability law):

  "Hence `f_t > 0` for every `t > 0`, and (dissipation) may be integrated from
  an arbitrarily small positive time and continued to `t = 0` by continuity of
  `t ↦ H(f_t)`.  Start from a point mass, so that `H(f_0) = log C_n ≤ n log 4`."

Here `f_t = contDens n μ t = (μ S_t)/π`, `H = ent n`, `D_n = diss n`,
`N_n = numPairs n`.
-/
import Dyckcert.UpperBound.PointMass.Positivity
import Dyckcert.TowardsUpperBound.Bridge
namespace DyckCert
namespace PointMass

open Finset SectionTwelve

/-- Restarting the semigroup at time `a`. -/
lemma contDens_restart (n : ℕ) (μ : DyckWordN n → ℝ) (a s : ℝ) :
    contDens n μ s = contDens n (contDist n μ a) (s - a) := by
  funext y
  unfold contDens
  rw [SectionTwelveAssembly.contDist_add, show a + (s - a) = s by ring]

/-- **The dissipation identity at every positive time** (paper eq.
`dissipation`), for ANY initial probability law `μ` (in particular a point
mass): `−(d/dt) H(f_t) = D_n(f_t)/N_n` for `t > 0`. -/
theorem hasDerivAt_ent_contDens_of_prob (n : ℕ) (hn : 1 ≤ n) (μ : DyckWordN n → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hsum : ∑ x, μ x = 1) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => ent n (contDens n μ s))
      (-(diss n (contDens n μ t)) / (numPairs n : ℝ)) t := by
  set ν := contDist n μ (t / 2) with hνdef
  have hν : ∀ x, 0 < ν x := contDist_pos_of_prob n μ hμ hsum (by linarith)
  have hνsum : ∑ x, ν x = 1 := by rw [hνdef, contDist_mass n hn μ, hsum]
  have h := hasDerivAt_ent_contDens n hn ν hν hνsum (t := t - t / 2) (by linarith)
  have hfun : (fun s : ℝ => ent n (contDens n μ s))
      = fun s : ℝ => ent n (contDens n ν (s - t / 2)) := by
    funext s; rw [contDens_restart n μ (t / 2) s]
  have hval : contDens n ν (t - t / 2) = contDens n μ t :=
    (contDens_restart n μ (t / 2) t).symm
  rw [hfun]
  rw [hval] at h
  exact h.comp_sub_const t (t / 2)

/-- **Continuity of `t ↦ H(f_t)`** on all of `ℝ` (in particular at `t = 0`),
for any initial vector of total mass one. -/
theorem continuous_ent_contDens (n : ℕ) (hn : 1 ≤ n) (μ : DyckWordN n → ℝ)
    (hsum : ∑ x, μ x = 1) : Continuous fun s : ℝ => ent n (contDens n μ s) := by
  have hfun : (fun s : ℝ => ent n (contDens n μ s))
      = fun s : ℝ => (∑ y, contDens n μ s y * Real.log (contDens n μ s y))
          / (Fintype.card (DyckWordN n) : ℝ) :=
    funext (ent_contDens n hn μ hsum)
  rw [hfun]
  refine Continuous.div_const (continuous_finsetSum _ fun y _ => ?_) _
  have hc : Continuous fun s : ℝ => contDens n μ s y :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_contDens n μ s y).continuousAt
  exact Real.continuous_mul_log.comp hc

/-- The dissipation is nonnegative at positive times. -/
lemma diss_contDens_nonneg (n : ℕ) (μ : DyckWordN n → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hsum : ∑ x, μ x = 1) {t : ℝ} (ht : 0 < t) : 0 ≤ diss n (contDens n μ t) :=
  UpperAssembly.diss_nonneg n _ (contDens_pos_of_prob n μ hμ hsum ht)

/-- **The dissipation identity, integrated from `t = 0`** (paper: "(dissipation)
may be integrated from an arbitrarily small positive time and continued to
`t = 0` by continuity"): for ANY initial probability law `μ` (in particular a
point mass) and `t ≥ 0`, `H(f_0) − H(f_t) = ∫₀ᵗ D_n(f_u)/N_n du`; the
integrand is interval-integrable on `[0, t]`. -/
theorem ent_sub_ent_eq_integral (n : ℕ) (hn : 1 ≤ n) (μ : DyckWordN n → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hsum : ∑ x, μ x = 1) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun u : ℝ => diss n (contDens n μ u) / (numPairs n : ℝ))
        MeasureTheory.volume 0 t ∧
      ent n (contDens n μ 0) - ent n (contDens n μ t)
        = ∫ u in (0 : ℝ)..t, diss n (contDens n μ u) / (numPairs n : ℝ) := by
  have hc : Continuous fun u : ℝ => -ent n (contDens n μ u) :=
    (continuous_ent_contDens n hn μ hsum).neg
  have hderiv : ∀ u ∈ Set.Ioo (min 0 t) (max 0 t),
      HasDerivAt (fun u : ℝ => -ent n (contDens n μ u))
        (diss n (contDens n μ u) / (numPairs n : ℝ)) u := by
    intro u hu
    rw [min_eq_left ht, max_eq_right ht] at hu
    have h := (hasDerivAt_ent_contDens_of_prob n hn μ hμ hsum hu.1).neg
    rwa [neg_div, neg_neg] at h
  have hpos : ∀ u ∈ Set.Ioo (min 0 t) (max 0 t),
      0 ≤ diss n (contDens n μ u) / (numPairs n : ℝ) := by
    intro u hu
    rw [min_eq_left ht, max_eq_right ht] at hu
    exact div_nonneg (diss_contDens_nonneg n μ hμ hsum hu.1) (Nat.cast_nonneg _)
  have hint := intervalIntegral.intervalIntegrable_deriv_of_nonneg hc.continuousOn hderiv hpos
  refine ⟨hint, ?_⟩
  have hderiv' : ∀ u ∈ Set.Ioo 0 t,
      HasDerivAt (fun u : ℝ => -ent n (contDens n μ u))
        (diss n (contDens n μ u) / (numPairs n : ℝ)) u := by
    intro u hu
    exact hderiv u (by rw [min_eq_left ht, max_eq_right ht]; exact hu)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc.continuousOn
    hderiv' hint
  rw [hFTC]
  ring

/-! ### Specialization to a point mass `δ_{x₀}` -/

/-- **Eq. `dissipation` from a point mass**, at every positive time:
`−(d/dt) H(f_t) = D_n(f_t)/N_n` for `t > 0`, `f_t = (δ_{x₀} S_t)/π`. -/
theorem hasDerivAt_ent_contDens_delta (n : ℕ) (hn : 1 ≤ n) (x₀ : DyckWordN n) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => ent n (contDens n (SectionTwelveAssembly.deltaR n x₀) s))
      (-(diss n (contDens n (SectionTwelveAssembly.deltaR n x₀) t)) / (numPairs n : ℝ)) t :=
  hasDerivAt_ent_contDens_of_prob n hn _ (SectionTwelveAssembly.deltaR_nonneg n x₀)
    (SectionTwelveAssembly.deltaR_sum n x₀) ht

/-- Continuity of `t ↦ H(f_t)` from a point mass (in particular at `t = 0`). -/
theorem continuous_ent_contDens_delta (n : ℕ) (hn : 1 ≤ n) (x₀ : DyckWordN n) :
    Continuous fun s : ℝ => ent n (contDens n (SectionTwelveAssembly.deltaR n x₀) s) :=
  continuous_ent_contDens n hn _ (SectionTwelveAssembly.deltaR_sum n x₀)

/-- The integrated dissipation identity from a point mass, continued to `t = 0`. -/
theorem ent_sub_ent_eq_integral_delta (n : ℕ) (hn : 1 ≤ n) (x₀ : DyckWordN n) {t : ℝ}
    (ht : 0 ≤ t) :
    IntervalIntegrable (fun u : ℝ =>
        diss n (contDens n (SectionTwelveAssembly.deltaR n x₀) u) / (numPairs n : ℝ))
        MeasureTheory.volume 0 t ∧
      ent n (contDens n (SectionTwelveAssembly.deltaR n x₀) 0)
          - ent n (contDens n (SectionTwelveAssembly.deltaR n x₀) t)
        = ∫ u in (0 : ℝ)..t,
            diss n (contDens n (SectionTwelveAssembly.deltaR n x₀) u) / (numPairs n : ℝ) :=
  ent_sub_ent_eq_integral n hn _ (SectionTwelveAssembly.deltaR_nonneg n x₀)
    (SectionTwelveAssembly.deltaR_sum n x₀) ht

end PointMass
end DyckCert
