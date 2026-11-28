/-
Paper §`sec:mixing` ("Continuous time: entropy decay"):

  "Hence `f_t > 0` for every `t > 0`."

From ANY nonnegative, nonzero initial law (in particular a point mass), the
continuous-time law is strictly positive at every positive time.  Proof: the
first two Poisson terms give `μS_s ≥ e^{-s}(μ + s·μP)`, so positivity spreads
along one legal edge in any positive time; restart with the semigroup law and
follow a path given by connectivity (`adj_connected`).
-/
import Dyckcert.UpperBound.PointMass.Connectivity
import Dyckcert.UpperBound.SectionTwelveAssembly
namespace DyckCert
namespace PointMass

open Finset NormedSpace SectionTwelve
open scoped Nat

/-- The Poisson series of `contDist` is summable. -/
lemma poisson_summable (n : ℕ) (μ : DyckWordN n → ℝ) (t : ℝ) (y : DyckWordN n) :
    Summable fun k : ℕ => ((k ! : ℝ)⁻¹ * t ^ k) * (((Pop n) ^ k) μ y) := by
  have hs : Summable fun k : ℕ => ((k ! : ℝ)⁻¹) • (t • Pop n) ^ k :=
    expSeries_summable' (t • Pop n)
  have h2 := hs.mapL ((ContinuousLinearMap.proj y : (DyckWordN n → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ (DyckWordN n → ℝ) μ))
  refine h2.congr fun k => ?_
  simp only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.proj_apply, smul_pow,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The first two Poisson terms: `μS_s ≥ e^{-s}(μ + s·μP)` for `μ ≥ 0`, `s ≥ 0`. -/
lemma contDist_ge_two_terms (n : ℕ) (ν : DyckWordN n → ℝ) (hν : ∀ x, 0 ≤ ν x) {s : ℝ}
    (hs : 0 ≤ s) (y : DyckWordN n) :
    Real.exp (-s) * (ν y + s * Pop n ν y) ≤ contDist n ν s y := by
  rw [contDist_poisson]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hnn : ∀ k, 0 ≤ ((k ! : ℝ)⁻¹ * s ^ k) * (((Pop n) ^ k) ν y) := fun k =>
    mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hs k)) (Pop_pow_nonneg n k ν hν y)
  have h := Summable.sum_le_tsum (range 2) (fun k _ => hnn k) (poisson_summable n ν s y)
  simpa [Finset.sum_range_succ] using h

/-- Positivity persists at a site. -/
lemma contDist_pos_self (n : ℕ) (ν : DyckWordN n → ℝ) (hν : ∀ x, 0 ≤ ν x)
    {x : DyckWordN n} (hx : 0 < ν x) {s : ℝ} (hs : 0 ≤ s) : 0 < contDist n ν s x := by
  have h := contDist_ge_two_terms n ν hν hs x
  have hP : 0 ≤ Pop n ν x :=
    Finset.sum_nonneg fun z _ => mul_nonneg (hν z) (P_nonneg_real n z x)
  have hpos : 0 < Real.exp (-s) * (ν x + s * Pop n ν x) :=
    mul_pos (Real.exp_pos _) (by nlinarith)
  linarith

/-- Legal edges have positive transition probability. -/
lemma P_pos_of_adj (n : ℕ) {x y : DyckWordN n} (h : Adj n x y) : (0 : ℝ) < (P n x y : ℝ) := by
  rw [P_eq_of_ne n h.1, if_pos h]
  obtain ⟨i, j, hij, -⟩ := h.2
  have hn : 1 ≤ n := by
    have h1 := j.isLt
    have h2 : (i : ℕ) < j := hij
    omega
  have hq := numPairs_pos n hn
  have hr : (0 : ℝ) < ((numPairs n : ℕ) : ℝ) := by exact_mod_cast hq
  exact div_pos one_pos hr

/-- Positivity spreads along a legal edge in any positive time. -/
lemma contDist_pos_of_adj (n : ℕ) (ν : DyckWordN n → ℝ) (hν : ∀ x, 0 ≤ ν x)
    {x y : DyckWordN n} (hx : 0 < ν x) (hxy : Adj n x y) {s : ℝ} (hs : 0 < s) :
    0 < contDist n ν s y := by
  have h := contDist_ge_two_terms n ν hν hs.le y
  have hle : ν x * (P n x y : ℝ) ≤ Pop n ν y := by
    rw [Pop_apply]
    exact Finset.single_le_sum (f := fun z => ν z * (P n z y : ℝ))
      (fun z _ => mul_nonneg (hν z) (P_nonneg_real n z y)) (mem_univ x)
  have hxP : 0 < ν x * (P n x y : ℝ) := mul_pos hx (P_pos_of_adj n hxy)
  have hpos : 0 < Real.exp (-s) * (ν y + s * Pop n ν y) := by
    refine mul_pos (Real.exp_pos _) ?_
    have := hν y
    have : 0 < s * Pop n ν y := mul_pos hs (lt_of_lt_of_le hxP hle)
    linarith
  linarith

/-- Positivity spreads along any path of legal edges in any positive time. -/
lemma contDist_pos_of_reach (n : ℕ) (ν : DyckWordN n → ℝ) (hν : ∀ x, 0 ≤ ν x)
    {x y : DyckWordN n} (hx : 0 < ν x) (hxy : Relation.ReflTransGen (Adj n) x y) :
    ∀ {s : ℝ}, 0 < s → 0 < contDist n ν s y := by
  induction hxy with
  | refl => intro s hs; exact contDist_pos_self n ν hν hx hs.le
  | tail _ hzy ih =>
    intro s hs
    have hs2 : 0 < s / 2 := by linarith
    rw [show s = s / 2 + s / 2 by ring, ← SectionTwelveAssembly.contDist_add]
    exact contDist_pos_of_adj n _ (fun w => contDist_nonneg n ν hν hs2.le w) (ih hs2) hzy hs2

/-- **`f_t > 0` for every `t > 0`** (paper §`sec:mixing`), from ANY nonnegative,
nonzero initial vector `μ`: the law `μ S_t` is strictly positive everywhere. -/
theorem contDist_pos_of_nonneg (n : ℕ) (μ : DyckWordN n → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hne : ∃ x, 0 < μ x) {t : ℝ} (ht : 0 < t) (y : DyckWordN n) : 0 < contDist n μ t y := by
  obtain ⟨x, hx⟩ := hne
  exact contDist_pos_of_reach n μ hμ hx (adj_connected n x y) ht

/-- A probability vector charges some point. -/
lemma exists_pos_of_prob (n : ℕ) (μ : DyckWordN n → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hsum : ∑ x, μ x = 1) : ∃ x, 0 < μ x := by
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  have h0 : ∑ x, μ x = 0 :=
    Finset.sum_eq_zero fun x _ => le_antisymm (hcon x) (hμ x)
  rw [h0] at hsum
  exact zero_ne_one hsum

/-- **`f_t > 0` for every `t > 0`**, for ANY initial probability law `μ`. -/
theorem contDist_pos_of_prob (n : ℕ) (μ : DyckWordN n → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hsum : ∑ x, μ x = 1) {t : ℝ} (ht : 0 < t) (y : DyckWordN n) : 0 < contDist n μ t y :=
  contDist_pos_of_nonneg n μ hμ (exists_pos_of_prob n μ hμ hsum) ht y

/-- **`f_t > 0` for every `t > 0`, from a point mass.** -/
theorem contDist_delta_pos (n : ℕ) (x₀ : DyckWordN n) {t : ℝ} (ht : 0 < t)
    (y : DyckWordN n) : 0 < contDist n (SectionTwelveAssembly.deltaR n x₀) t y :=
  contDist_pos_of_prob n _ (SectionTwelveAssembly.deltaR_nonneg n x₀)
    (SectionTwelveAssembly.deltaR_sum n x₀) ht y

/-- The density `f_t = (μ S_t)/π` is strictly positive for `t > 0`, for ANY
initial probability law `μ`. -/
theorem contDens_pos_of_prob (n : ℕ) (μ : DyckWordN n → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hsum : ∑ x, μ x = 1) {t : ℝ} (ht : 0 < t) (y : DyckWordN n) : 0 < contDens n μ t y :=
  mul_pos (contDist_pos_of_prob n μ hμ hsum ht y) (card_pos_real n)

end PointMass
end DyckCert
