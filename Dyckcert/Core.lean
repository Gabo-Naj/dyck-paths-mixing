/-
Core assembly of the final theorems (used by `Dyckcert/Main.lean`, which lists every
result of the paper with its full statement).
-/
import Dyckcert.UpperBound.MixingOfGap
import Dyckcert.SpectralGap.MatroidPoincare
import Dyckcert.SpectralGap.GapTwelve
import Dyckcert.SpectralGap.GapUpperExact
import Dyckcert.UpperBound.LPW
import Dyckcert.UpperBound.LPWEta
import Dyckcert.LowerBound.LowerAssembly
import Dyckcert.Setup.Stationary
import Dyckcert.SpectralGap.AllCut
import Dyckcert.SpectralGap.AllCutFrame
namespace DyckCert

open Finset

/-- **gap(L_n) ≥ n/12** for every `n ≥ 2` (paper Appendix `app:gap`, the theorem of
"A simpler linear spectral gap for Dyck transpositions"), with no hypotheses. -/
theorem gap_lower_n12 (n : ℕ) (hn : 2 ≤ n) (f : DyckWordN n → ℝ) (h0 : ∑ x, f x = 0) :
    (n : ℝ) / 12 * nrm2 n f ≤ dirich n f :=
  gap_lower_twelve MatroidPoincare.matroidPoincare n hn f h0

/-- **gap(L_n) ≤ n** (paper Proposition `prop:gapupper`), with no hypotheses. -/
theorem gap_upper_n (n : ℕ) (hn : 2 ≤ n) :
    ∃ f : DyckWordN n → ℝ, (∑ x, f x = 0) ∧ (∃ x, f x ≠ 0) ∧
      (∑ x, ∑ y, if Adj n x y then (f x - f y) ^ 2 / 2 else 0) ≤ (n : ℝ) * ∑ x, f x ^ 2 :=
  gap_upper_exact n hn

/-- The lazy/continuous comparison of paper §`sec:disc`, proved from LPW Theorem 20.3(ii)
(`LPW.thm20_3_ii`) and the quantitative form of LPW Lemma 20.4 (`LPW.etaSmall`). -/
theorem lazyContinuousComparison : SectionTwelveAssembly.LazyContinuousComparison :=
  LPW.lazyContinuousComparison_of_etaSmall LPW.etaSmall

/-- **Theorem `thm:main`, upper bound**: `t_mix(1/4) ≤ C·n·log(en)`, assuming only the
Cryan–Guo–Mousa entropy contraction (Ann. Probab. 49 (2021) 506–525), stated for an
abstract finite basis family satisfying the exchange axiom. -/
theorem mixing_upper_main (hCGM : OneSided.CGMContraction) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ t : ℕ,
      C * (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) ≤ (t : ℝ) →
      ∀ x₀ : DyckWordN n, (tvDist n (dist n (delta n x₀) t) (pi' n) : ℝ) ≤ 1 / 4 := by
  refine SectionTwelveAssembly.mixing_upper_of_gap
    (OneSided.cgmFactorization_of_abstract hCGM) ?_ lazyContinuousComparison
  refine gap45_of_linear (1 / 12) (by norm_num) ?_
  intro n hn f h0
  have h := gap_lower_n12 n hn f h0
  have hcomm : (1 / 12 : ℝ) * n = (n : ℝ) / 12 := by ring
  rw [hcomm]
  exact h

/-- **gap(L_n) ≥ (n+6)/3** for every `n ≥ 3` (paper Theorem `thm:gapintro`, all-cut
argument), with no hypotheses. -/
theorem gap_lower_n6 (n : ℕ) (hn : 3 ≤ n) (f : DyckWordN n → ℝ) (h0 : ∑ x, f x = 0) :
    ((n : ℝ) + 6) / 3 * nrm2 n f ≤ dirich n f :=
  gap_lower_allcut MatroidPoincare.matroidPoincare (fun m hm => allCutFrame m hm) n hn f h0

/-- **Theorem `thm:gapintro`** in full: for `n ≥ 3`, `(n+6)/3 ≤ gap(L_n) ≤ n`; and
`gap(L_2) = 2`. The gap is stated through its Rayleigh-quotient characterisation:
the lower bound for every mean-zero `f`, the upper bound by an explicit witness. -/
theorem spectral_gap_theorem :
    (∀ n : ℕ, 3 ≤ n → ∀ f : DyckWordN n → ℝ, ∑ x, f x = 0 →
        ((n : ℝ) + 6) / 3 * nrm2 n f ≤ dirich n f) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ f : DyckWordN n → ℝ, (∑ x, f x = 0) ∧ (∃ x, f x ≠ 0) ∧
        dirich n f ≤ (n : ℝ) * nrm2 n f) ∧
    (∀ f : DyckWordN 2 → ℝ, ∑ x, f x = 0 → 2 * nrm2 2 f ≤ dirich 2 f) ∧
    (∃ f : DyckWordN 2 → ℝ, (∑ x, f x = 0) ∧ f ≠ 0 ∧ dirich 2 f = 2 * nrm2 2 f) := by
  refine ⟨gap_lower_n6, ?_, gap_two, gap_two_sharp⟩
  intro n hn
  obtain ⟨f, h0, hne, hle⟩ := gap_upper_exact n hn
  exact ⟨f, h0, hne, hle⟩

/-- **gap(L_n) ≥ n/3 for every `n ≥ 2`** ("in particular" clause of `thm:gapintro`). -/
theorem gap_lower_n3 (n : ℕ) (hn : 2 ≤ n) (f : DyckWordN n → ℝ) (h0 : ∑ x, f x = 0) :
    (n : ℝ) / 3 * nrm2 n f ≤ dirich n f := by
  rcases Nat.lt_or_ge n 3 with h | h
  · have h2 : n = 2 := by omega
    subst h2
    have := gap_two f h0
    norm_num at this ⊢
    nlinarith [nrm2_nonneg 2 f]
  · have h6 := gap_lower_n6 n h f h0
    have hle : (n : ℝ) / 3 ≤ ((n : ℝ) + 6) / 3 := by linarith
    exact le_trans (mul_le_mul_of_nonneg_right hle (nrm2_nonneg n f)) h6

end DyckCert
