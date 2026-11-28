/-
Levin–Peres–Wilmer, *Markov Chains and Mixing Times*, 2nd ed., Theorem 20.3(ii), and its use
for the Dyck transposition chain: `LPW.EtaSmall → SectionTwelveAssembly.LazyContinuousComparison`.

* `Dyckcert/UpperBound/LPW/Heat.lean`     — stochastic powers, the heat kernel `e^{t(P−I)}` and its
  Poisson representation.
* `Dyckcert/UpperBound/LPW/Thm20_3.lean`  — the general statement `Thm20_3_ii` and its proof.
* this file                    — the application to the Dyck chain.

Route: `P_n` is `1/2`-lazy, so `Q_n := 2P_n − I` is stochastic, `P_n = (I + Q_n)/2` is its
lazy version, and `e^{s(Q_n − I)} = e^{2s(P_n − I)}`.  With `M = ⌊m/4⌋`: discrete
monotonicity gives `TV(P_n^m) ≤ TV(P_n^{4M})`; Theorem 20.3(ii) for `Q_n` gives
`≤ TV(H^Q_M) + η_M = TV(contDist at 2M) + η_M`; continuous monotonicity and `2M ≥ m/4`
give `≤ TV(contDist at m/4) + η_M`.
-/
import Dyckcert.UpperBound.LPW.Thm20_3
import Dyckcert.UpperBound.SectionTwelveAssembly
namespace DyckCert
namespace LPW

open Finset
open NormedSpace
open SectionTwelve SectionTwelveAssembly
open scoped Nat Matrix

namespace F1

/-- The Dyck transition matrix as a real matrix. -/
noncomputable def PR (n : ℕ) : Matrix (DyckWordN n) (DyckWordN n) ℝ :=
  fun x y => (P n x y : ℝ)

/-- `Q_n = 2 P_n − I`, the chain whose lazy version is `P_n`. -/
noncomputable def QR (n : ℕ) : Matrix (DyckWordN n) (DyckWordN n) ℝ :=
  (2 : ℝ) • PR n - 1

lemma PR_nonneg (n : ℕ) (x y : DyckWordN n) : 0 ≤ PR n x y := P_nonneg_real n x y

lemma PR_rowsum (n : ℕ) (hn : 1 ≤ n) (x : DyckWordN n) : ∑ y, PR n x y = 1 :=
  sum_P_row_real n hn x

lemma QR_nonneg (n : ℕ) (hlazy : ∀ x : DyckWordN n, 1 - P n x x < 1 / 2)
    (x y : DyckWordN n) : 0 ≤ QR n x y := by
  unfold QR
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    have h : (1 / 2 : ℚ) < P n x x := by linarith [hlazy x]
    have hR : ((1 / 2 : ℚ) : ℝ) < (P n x x : ℝ) := Rat.cast_lt.mpr h
    push_cast at hR
    unfold PR
    linarith
  · rw [if_neg hxy]
    have := PR_nonneg n x y
    linarith

lemma QR_rowsum (n : ℕ) (hn : 1 ≤ n) (x : DyckWordN n) : ∑ y, QR n x y = 1 := by
  unfold QR
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, PR_rowsum n hn x]
  simp [Matrix.one_apply]
  norm_num

/-- `P_n` is the lazy version of `Q_n`. -/
lemma lazy_QR (n : ℕ) : (1 / 2 : ℝ) • (1 + QR n) = PR n := by
  unfold QR
  rw [add_sub_cancel, smul_smul]
  norm_num

lemma piR_stationary_PR (n : ℕ) (hn : 1 ≤ n) : piR n ᵥ* PR n = piR n := by
  funext y
  have h := congrFun (Gen_piR n hn) y
  rw [Gen_apply, Pi.zero_apply] at h
  rw [Matrix.vecMul, dotProduct]
  unfold PR
  linarith

lemma piR_stationary_QR (n : ℕ) (hn : 1 ≤ n) : piR n ᵥ* QR n = piR n := by
  unfold QR
  rw [Matrix.vecMul_sub, Matrix.vecMul_smul, piR_stationary_PR n hn, Matrix.vecMul_one,
    two_smul, add_sub_cancel_right]

/-- `M(Q − I) = 2M(P − I)`, so the heat kernel of `Q_n` at time `M` is that of `P_n` at
time `2M`. -/
lemma exp_QR (n : ℕ) (s : ℝ) :
    NormedSpace.exp (s • (QR n - 1)) = heat (PR n) (2 * s) := by
  unfold heat QR
  congr 1
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-! ## Identifying the rows with `dist` and `contDist` -/

/-- `v ↦ vP_n` iterated `k` times is `v ↦ v P_n^k`. -/
lemma Pop_pow_apply (n k : ℕ) (v : DyckWordN n → ℝ) : (Pop n ^ k) v = v ᵥ* (PR n ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ, ← Matrix.vecMul_vecMul]
      funext y
      rw [Pop_apply, Matrix.vecMul, dotProduct]
      rfl

lemma deltaR_vecMul (n : ℕ) (x₀ : DyckWordN n) (A : Matrix (DyckWordN n) (DyckWordN n) ℝ) :
    deltaR n x₀ ᵥ* A = A x₀ := by
  funext y
  rw [Matrix.vecMul, dotProduct]
  simp [deltaR_apply]

/-- The continuous-time law from `x₀` is row `x₀` of the heat kernel `e^{t(P_n − I)}`. -/
lemma contDist_deltaR_eq_heat (n : ℕ) (hn : 1 ≤ n) (x₀ : DyckWordN n) (t : ℝ)
    (y : DyckWordN n) : contDist n (deltaR n x₀) t y = heat (PR n) t x₀ y := by
  have h := hasSum_heat_mul_pow (PR_nonneg n) (PR_rowsum n hn) t 0 x₀ y
  rw [pow_zero, mul_one] at h
  rw [contDist_poisson, ← h.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [Pop_pow_apply, deltaR_vecMul, add_zero]
  ring

/-- The discrete law after `k` steps from `x₀` is row `x₀` of `P_n^k`. -/
lemma dist_delta_cast (n : ℕ) (x₀ : DyckWordN n) (k : ℕ) (y : DyckWordN n) :
    ((dist n (delta n x₀) k y : ℚ) : ℝ) = (PR n ^ k) x₀ y := by
  induction k generalizing y with
  | zero =>
      by_cases h : y = x₀
      · subst h; simp [dist, delta]
      · simp [dist, delta, h, Ne.symm h]
  | succ k ih =>
      rw [show dist n (delta n x₀) (k + 1) = stepDist n (dist n (delta n x₀) k) from
        Function.iterate_succ_apply' _ _ _]
      unfold stepDist
      push_cast
      rw [pow_succ, Matrix.mul_apply]
      simp_rw [ih]
      rfl

lemma tvDist_cast (n : ℕ) (μ ν : DyckWordN n → ℚ) :
    ((tvDist n μ ν : ℚ) : ℝ) = (∑ x, |(μ x : ℝ) - (ν x : ℝ)|) / 2 := by
  unfold tvDist
  push_cast
  rfl

end F1

open F1

/-! ## The comparison for the Dyck chain -/

/-- **The Levin–Peres–Wilmer comparison for the Dyck chain, from Lemma 20.4.**

Given `η_M ≤ 1/8` for `M ≥ m₁` (`EtaSmall`, the quantitative Lemma 20.4), take
`m₀ = 4m₁ + 4` and `M = ⌊m/4⌋`.  Discrete monotonicity: `TV(P_n^m) ≤ TV(P_n^{4M})`.
Theorem 20.3(ii) for `Q_n = 2P_n − I` (stochastic by laziness, with lazy version `P_n` and
stationary law `π`): `TV(P_n^{4M}) ≤ TV(e^{M(Q_n − I)}) + η_M`, and
`e^{M(Q_n−I)} = e^{2M(P_n − I)}` is `contDist` at time `2M`.  Continuous monotonicity and
`2M ≥ m/4` (as `M ≥ 1`) finish. -/
theorem lazyContinuousComparison_of_etaSmall (hEta : EtaSmall) :
    SectionTwelveAssembly.LazyContinuousComparison := by
  obtain ⟨m₁, hm₁⟩ := hEta
  refine ⟨4 * m₁ + 4, ?_⟩
  intro n hn hlazy x₀ m hm
  have hn1 : 1 ≤ n := by omega
  obtain ⟨M, hMdef⟩ : ∃ M, M = m / 4 := ⟨_, rfl⟩
  have hM1 : m₁ ≤ M := by omega
  have h4M : 4 * M ≤ m := by omega
  have h8M : m ≤ 8 * M := by omega
  -- discrete monotonicity
  have hmono := tvDist_dist_pi_le n hn1 (delta n x₀) (4 * M) (m - 4 * M)
  rw [Nat.add_sub_cancel' h4M] at hmono
  have hmonoR : (tvDist n (dist n (delta n x₀) m) (pi' n) : ℝ)
      ≤ (tvDist n (dist n (delta n x₀) (4 * M)) (pi' n) : ℝ) := by exact_mod_cast hmono
  -- Theorem 20.3(ii) for `Q_n`
  have hthm := thm20_3_ii.{0} (DyckWordN n) (QR n) (piR n) (QR_nonneg n hlazy)
    (QR_rowsum n hn1) (piR_stationary_QR n hn1) M x₀
  rw [lazy_QR, exp_QR] at hthm
  have hL : (tvDist n (dist n (delta n x₀) (4 * M)) (pi' n) : ℝ)
      = (1 / 2) * ∑ y, |(PR n ^ (4 * M)) x₀ y - piR n y| := by
    rw [tvDist_cast]
    simp_rw [dist_delta_cast]
    unfold piR
    ring
  have hR : (1 / 2 : ℝ) * ∑ y, |heat (PR n) (2 * (M : ℝ)) x₀ y - piR n y|
      = tvR n (contDist n (deltaR n x₀) (2 * (M : ℝ))) (piR n) := by
    unfold tvR
    simp_rw [contDist_deltaR_eq_heat n hn1 x₀]
    ring
  -- continuous monotonicity, `m/4 ≤ 2M`
  have hle : (m : ℝ) / 4 ≤ 2 * (M : ℝ) := by
    have : (m : ℝ) ≤ 8 * (M : ℝ) := by exact_mod_cast h8M
    linarith
  have hcm := tvR_contDist_pi_le n hn1 (deltaR n x₀) (s := (m : ℝ) / 4)
    (t := 2 * (M : ℝ) - (m : ℝ) / 4) (by linarith)
  rw [add_sub_cancel] at hcm
  have heta := hm₁ M hM1
  linarith

end LPW
end DyckCert
