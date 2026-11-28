import Dyckcert.UpperBound.WarmStart.Contraction
import Dyckcert.UpperBound.UpperInternal
import Dyckcert.Setup.Laplacian

/-!
# The relaxation time of `P_n` is of order exactly `n` (last sentence of `thm:gapintro`)

Conventions.
* `WarmStart.gapL n` is `gap(L_n)`, the infimum of the Rayleigh quotient
  `dirich n f / nrm2 n f = ⟨f, L_n f⟩_π / ⟨f, f⟩_π` over nonzero mean-zero `f`.
* `WarmStart.lambdaN n = gap(L_n) / N_n`.
* `gapP n` is the spectral gap of `P_n` itself, the infimum over nonzero mean-zero `f` of
  `⟨f, (I − P_n) f⟩_π / ⟨f, f⟩_π`; `botP n` is the infimum of `⟨f, (I + P_n) f⟩_π / ⟨f, f⟩_π`
  (that is, `1 + λ_min` on mean-zero functions); the absolute spectral gap is
  `gapAbs n = min (gapP n) (botP n)` and the relaxation time is `tRel n = 1 / gapAbs n`
  (Levin–Peres–Wilmer's `t_rel = 1/γ⋆`). All quotients are written unnormalised (`∑_x`), the
  factor `1/M` of `π` cancelling in each ratio.
-/

namespace DyckCert
namespace Relaxation

open Finset

/-- `gap(L_n) ≤ n` for `n ≥ 2` (upper half of `thm:gapintro`, as a bound on `gapL`). -/
theorem gapL_le (n : ℕ) (hn : 2 ≤ n) : WarmStart.gapL n ≤ n := by
  obtain ⟨f, h0, ⟨x, hx⟩, hle⟩ := spectral_gap_theorem.2.1 n hn
  have hf : f ≠ 0 := fun h => hx (by rw [h]; rfl)
  have hpos := WarmStart.nrm2_pos_of_ne n f hf
  have hbdd : BddBelow (Set.range fun g : {f : DyckWordN n → ℝ // ∑ x, f x = 0 ∧ f ≠ 0} =>
      dirich n g.1 / nrm2 n g.1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact div_nonneg (dirich_nonneg n g.1) (nrm2_nonneg n g.1)
  have h1 : WarmStart.gapL n ≤ dirich n f / nrm2 n f := ciInf_le hbdd ⟨f, h0, hf⟩
  have h2 : dirich n f / nrm2 n f ≤ n := by rw [div_le_iff₀ hpos]; exact hle
  exact h1.trans h2

/-- **`thm:gapintro`, last sentence, for `λ_n = gap(L_n)/N_n`.** For `n ≥ 2`,
`1/(3(2n−1)) ≤ λ_n ≤ 1/(2n−1)`. -/
theorem lambdaN_bounds (n : ℕ) (hn : 2 ≤ n) :
    1 / (3 * (2 * (n : ℝ) - 1)) ≤ WarmStart.lambdaN n ∧
      WarmStart.lambdaN n ≤ 1 / (2 * (n : ℝ) - 1) := by
  obtain ⟨hlo, heq, -⟩ := WarmStart.lambdaN_ge n hn
  refine ⟨heq ▸ hlo, ?_⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN := SectionTwelve.numPairs_real n (by omega)
  unfold WarmStart.lambdaN
  rw [hN, div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith [gapL_le n hn]

/-- Equivalently, `2n − 1 ≤ 1/λ_n ≤ 3(2n−1)` for `n ≥ 2`. -/
theorem inv_lambdaN_bounds (n : ℕ) (hn : 2 ≤ n) :
    2 * (n : ℝ) - 1 ≤ 1 / WarmStart.lambdaN n ∧
      1 / WarmStart.lambdaN n ≤ 3 * (2 * (n : ℝ) - 1) := by
  obtain ⟨hlo, hhi⟩ := lambdaN_bounds n hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ha : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hpos : 0 < WarmStart.lambdaN n := lt_of_lt_of_le (by positivity) hlo
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hpos]
    rw [le_div_iff₀ ha] at hhi
    linarith [mul_comm (WarmStart.lambdaN n) (2 * (n : ℝ) - 1)]
  · rw [div_le_iff₀ hpos]
    rw [div_le_iff₀ (by positivity)] at hlo
    linarith [mul_comm (WarmStart.lambdaN n) (3 * (2 * (n : ℝ) - 1))]

/-! ## The spectral gap and relaxation time of `P_n` itself -/

/-- Nonzero mean-zero functions on `D_n`. -/
abbrev MZ (n : ℕ) := {f : DyckWordN n → ℝ // ∑ x, f x = 0 ∧ f ≠ 0}

/-- The spectral gap of `P_n`: `inf ⟨f, (I − P_n) f⟩ / ⟨f, f⟩` over nonzero mean-zero `f`. -/
noncomputable def gapP (n : ℕ) : ℝ :=
  ⨅ f : MZ n, (∑ x, f.1 x * (f.1 x - ∑ y, (P n x y : ℝ) * f.1 y)) / nrm2 n f.1

/-- `1 + λ_min(P_n)` on mean-zero functions: `inf ⟨f, (I + P_n) f⟩ / ⟨f, f⟩`. -/
noncomputable def botP (n : ℕ) : ℝ :=
  ⨅ f : MZ n, (∑ x, f.1 x * (f.1 x + ∑ y, (P n x y : ℝ) * f.1 y)) / nrm2 n f.1

/-- The absolute spectral gap `γ⋆ = 1 − max(λ₂, |λ_min|) = min(gapP, botP)`. -/
noncomputable def gapAbs (n : ℕ) : ℝ := min (gapP n) (botP n)

/-- The relaxation time `t_rel = 1/γ⋆` of `P_n`. -/
noncomputable def tRel (n : ℕ) : ℝ := 1 / gapAbs n

/-- By `(eq:PL)`, `⟨f, (I − P_n) f⟩ = ⟨f, L_n f⟩ / N_n` (unnormalised). -/
lemma sum_mul_IminusP (n : ℕ) (hn : 1 ≤ n) (f : DyckWordN n → ℝ) :
    ∑ x, f x * (f x - ∑ y, (P n x y : ℝ) * f y) = dirich n f / (numPairs n : ℝ) := by
  rw [Laplacian.dirich_eq_sum_mul_lap, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Laplacian.eq_PL n hn f x, mul_div_assoc]

/-- **`gap(P_n) = gap(L_n)/N_n = λ_n`** for `n ≥ 1`. -/
theorem gapP_eq_lambdaN (n : ℕ) (hn : 1 ≤ n) : gapP n = WarmStart.lambdaN n := by
  unfold gapP WarmStart.lambdaN WarmStart.gapL
  rw [div_eq_mul_inv, Real.iInf_mul_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
  refine iInf_congr fun f => ?_
  rw [sum_mul_IminusP n hn]
  ring

/-- The degree of `x` in the transposition graph is less than `N_n/2` (laziness, `eq:lazy`). -/
lemma two_deg_le (n : ℕ) (hn : 1 ≤ n) (x : DyckWordN n) :
    2 * ((univ.filter fun z => Adj n x z).card : ℝ) ≤ (numPairs n : ℝ) := by
  have h := Laplacian.eq_PL_matrix n hn x x
  have hxx : ¬ Adj n x x := fun h => h.1 rfl
  simp only [if_true, Laplacian.lapMat, hxx, if_false, sub_zero] at h
  have hl : (1 : ℝ) - (P n x x : ℝ) < 1 / 2 := by
    have h0 := (Rat.cast_lt (K := ℝ)).2 (lazy_lt_half n hn x)
    push_cast at h0
    exact h0
  have hNpos : (0 : ℝ) < (numPairs n : ℝ) := by
    rw [SectionTwelve.numPairs_real n hn]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  rw [h, div_lt_iff₀ hNpos] at hl
  linarith

/-- `⟨f, L_n f⟩ ≤ N_n ⟨f, f⟩` (unnormalised), from laziness. -/
lemma dirich_le (n : ℕ) (hn : 1 ≤ n) (f : DyckWordN n → ℝ) :
    dirich n f ≤ (numPairs n : ℝ) * nrm2 n f := by
  have h1 : dirich n f ≤ ∑ x, ∑ y, if Adj n x y then f x ^ 2 + f y ^ 2 else 0 := by
    unfold dirich
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    split_ifs
    · nlinarith [sq_nonneg (f x + f y)]
    · exact le_rfl
  have h2 : (∑ x, ∑ y, if Adj n x y then f x ^ 2 + f y ^ 2 else 0)
      = 2 * ∑ x, ((univ.filter fun z => Adj n x z).card : ℝ) * f x ^ 2 := by
    have hs : (∑ x, ∑ y, if Adj n x y then f x ^ 2 + f y ^ 2 else 0)
        = (∑ x, ∑ y, if Adj n x y then f x ^ 2 else 0)
          + ∑ x, ∑ y, if Adj n x y then f y ^ 2 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    rw [hs, Laplacian.sum_adj_swap n (fun a _ => f a ^ 2), ← two_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [h2] at h1
  refine h1.trans ?_
  rw [nrm2, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have := two_deg_le n hn x
  nlinarith [sq_nonneg (f x)]

/-- On mean-zero (indeed all) `f`, `⟨f, (I + P_n) f⟩ ≥ ⟨f, f⟩`: `P_n` is positive semidefinite
because it is lazy. -/
lemma nrm2_le_sum_mul_IplusP (n : ℕ) (hn : 1 ≤ n) (f : DyckWordN n → ℝ) :
    nrm2 n f ≤ ∑ x, f x * (f x + ∑ y, (P n x y : ℝ) * f y) := by
  have he : (∑ x, f x * (f x + ∑ y, (P n x y : ℝ) * f y))
      = 2 * nrm2 n f - ∑ x, f x * (f x - ∑ y, (P n x y : ℝ) * f y) := by
    rw [nrm2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have hNpos : (0 : ℝ) < (numPairs n : ℝ) := by
    rw [SectionTwelve.numPairs_real n hn]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hd : dirich n f / (numPairs n : ℝ) ≤ nrm2 n f := by
    rw [div_le_iff₀ hNpos, mul_comm]
    exact dirich_le n hn f
  rw [he, sum_mul_IminusP n hn]
  linarith

/-- For `n ≥ 2` the absolute gap of `P_n` is its ordinary gap, `γ⋆ = gap(P_n) = λ_n`. -/
theorem gapAbs_eq (n : ℕ) (hn : 2 ≤ n) :
    gapAbs n = gapP n ∧ gapP n = WarmStart.lambdaN n := by
  have hgl := gapP_eq_lambdaN n (by omega)
  refine ⟨?_, hgl⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hle1 : gapP n ≤ 1 := by
    rw [hgl]
    refine (lambdaN_bounds n hn).2.trans ?_
    rw [div_le_one (by linarith)]
    linarith
  obtain ⟨f, h0, ⟨x, hx⟩, -⟩ := spectral_gap_theorem.2.1 n hn
  haveI : Nonempty (MZ n) := ⟨⟨f, h0, fun h => hx (by rw [h]; rfl)⟩⟩
  have hbot : 1 ≤ botP n := by
    refine le_ciInf fun g => ?_
    rw [le_div_iff₀ (WarmStart.nrm2_pos_of_ne n g.1 g.2.2), one_mul]
    exact nrm2_le_sum_mul_IplusP n (by omega) g.1
  exact min_eq_left (hle1.trans hbot)

/-- **`thm:gapintro`, last sentence: "the relaxation time of `P_n` is of order exactly `n`".**
For every `n ≥ 2` the relaxation time `t_rel = 1/γ⋆` of `P_n` equals `1/λ_n = N_n/gap(L_n)`
and satisfies `2n − 1 ≤ t_rel ≤ 3(2n − 1)`; in particular `n ≤ t_rel ≤ 6n`. -/
theorem relaxation_time_order_n (n : ℕ) (hn : 2 ≤ n) :
    tRel n = 1 / WarmStart.lambdaN n ∧
      2 * (n : ℝ) - 1 ≤ tRel n ∧ tRel n ≤ 3 * (2 * (n : ℝ) - 1) ∧
      (n : ℝ) ≤ tRel n ∧ tRel n ≤ 6 * n := by
  obtain ⟨h1, h2⟩ := gapAbs_eq n hn
  have ht : tRel n = 1 / WarmStart.lambdaN n := by rw [tRel, h1, h2]
  obtain ⟨hlo, hhi⟩ := inv_lambdaN_bounds n hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [ht]
  exact ⟨rfl, hlo, hhi, by linarith, by linarith⟩

end Relaxation
end DyckCert
