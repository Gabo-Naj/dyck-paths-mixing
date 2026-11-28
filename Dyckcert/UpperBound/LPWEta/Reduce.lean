/-
LPW Lemma 20.4, quantitative form: reduction of `EtaSmall` to two named inputs.

* `BinVariance` — Chebyshev input: `Var(Binomial(4m, 1/2)) = m` (book: `Y` has variance `m`).
* `CentralRatio` — local comparison: for large `m` and `|k − 2m| ≤ ⌊4√m⌋`,
  `P{Ψ + m = k} ≥ (15/16) P{Y = k}` (book: the Stirling step of Lemma 20.4, used one-sidedly).

The key identity is `η_m = ∑_{k ≤ 4m} (P{Y=k} − P{Ψ+m=k})⁺` (since `∑ P{Y=k} = 1`), so only a
*lower* bound on the Poisson terms in the central window is needed; the tails are controlled by
Chebyshev for `Y` alone.
-/
import Dyckcert.UpperBound.LPWStatements
namespace DyckCert
namespace LPW

open Finset

lemma binHalf_nonneg (N k : ℕ) : 0 ≤ binHalf N k := by unfold binHalf; positivity

lemma poi_nonneg {lam : ℝ} (hl : 0 ≤ lam) (k : ℕ) : 0 ≤ poi lam k := by
  unfold poi; positivity

lemma poiShift_nonneg (m k : ℕ) : 0 ≤ poiShift m k := by
  unfold poiShift
  split_ifs
  · exact poi_nonneg (Nat.cast_nonneg _) _
  · exact le_rfl

lemma sum_binHalf (N : ℕ) : ∑ k ∈ range (N + 1), binHalf N k = 1 := by
  unfold binHalf
  rw [← Finset.sum_div]
  have h : (∑ k ∈ range (N + 1), (N.choose k : ℝ)) = 2 ^ N := by
    exact_mod_cast Nat.sum_range_choose N
  rw [h]
  exact div_self (by positivity)

/-- `η_m` as the sum of positive parts of `P{Y=k} − P{Ψ+m=k}`. -/
lemma eta_eq (m : ℕ) :
    eta m = ∑ k ∈ range (4 * m + 1), max (binHalf (4 * m) k - poiShift m k) 0 := by
  unfold eta
  have h : ∀ k, |binHalf (4 * m) k - poiShift m k|
      = 2 * max (binHalf (4 * m) k - poiShift m k) 0 - (binHalf (4 * m) k - poiShift m k) := by
    intro k
    rcases le_total 0 (binHalf (4 * m) k - poiShift m k) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_binHalf]
  ring

/-- **(a) Chebyshev input.** `∑_{k ≤ 4m} (k − 2m)² P{Y = k} = m`, i.e. `Var(Y) = m` for
`Y ~ Binomial(4m, 1/2)` (LPW proof of Lemma 20.4, first step). -/
def BinVariance : Prop :=
  ∀ m : ℕ, ∑ k ∈ range (4 * m + 1), ((k : ℝ) - 2 * m) ^ 2 * binHalf (4 * m) k = (m : ℝ)

/-- **(b) Local comparison.** For all large `m`, uniformly for `|k − 2m| ≤ J := ⌊√(16m)⌋`,
`P{Ψ + m = k} ≥ (15/16) P{Y = k}` (LPW proof of Lemma 20.4, Stirling step, one-sided). -/
def CentralRatio : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ k : ℕ, k ≤ 4 * m → k ≤ 2 * m + Nat.sqrt (16 * m) →
    2 * m ≤ k + Nat.sqrt (16 * m) → (15 / 16 : ℝ) * binHalf (4 * m) k ≤ poiShift m k

/-- The ε-argument of Lemma 20.4: central part `≤ (1/16)·1`, Chebyshev tail `≤ m/(16m)`. -/
theorem etaSmall_of (hV : BinVariance) (hC : CentralRatio) : EtaSmall := by
  obtain ⟨M, hM⟩ := hC
  refine ⟨max M 1, fun m hm => ?_⟩
  have hM' : M ≤ m := le_trans (le_max_left _ _) hm
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  set J := Nat.sqrt (16 * m) with hJ
  have hJ1 : 16 * m < (J + 1) * (J + 1) := Nat.lt_succ_sqrt (16 * m)
  have h16 : (16 * m : ℝ) < ((J : ℝ) + 1) * ((J : ℝ) + 1) := by exact_mod_cast hJ1
  rw [eta_eq]
  have key : ∀ k ∈ range (4 * m + 1), max (binHalf (4 * m) k - poiShift m k) 0 ≤
      (1 / 16) * binHalf (4 * m) k
        + (1 / (16 * m)) * (((k : ℝ) - 2 * m) ^ 2 * binHalf (4 * m) k) := by
    intro k hk
    have hk' : k ≤ 4 * m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hb := binHalf_nonneg (4 * m) k
    have hp := poiShift_nonneg m k
    have hsq : 0 ≤ (1 / (16 * m)) * (((k : ℝ) - 2 * m) ^ 2 * binHalf (4 * m) k) := by
      positivity
    by_cases hc : k ≤ 2 * m + J ∧ 2 * m ≤ k + J
    · have := hM m hM' k hk' hc.1 hc.2
      apply max_le <;> linarith
    · have htail : (16 * m : ℝ) ≤ ((k : ℝ) - 2 * m) ^ 2 := by
        rcases not_and_or.mp hc with h | h
        · have h2 : J + 1 + 2 * m ≤ k := by omega
          have h3 : ((J + 1 + 2 * m : ℕ) : ℝ) ≤ k := by exact_mod_cast h2
          push_cast at h3
          nlinarith
        · have h2 : k + J + 1 ≤ 2 * m := by omega
          have h3 : ((k + J + 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast h2
          push_cast at h3
          nlinarith
      have h1 : 1 ≤ (1 / (16 * m)) * ((k : ℝ) - 2 * m) ^ 2 := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
        linarith
      have h4 : binHalf (4 * m) k ≤
          (1 / (16 * m)) * (((k : ℝ) - 2 * m) ^ 2 * binHalf (4 * m) k) := by
        rw [← mul_assoc]; nlinarith
      apply max_le <;> nlinarith
  calc _ ≤ ∑ k ∈ range (4 * m + 1), ((1 / 16) * binHalf (4 * m) k
        + (1 / (16 * m)) * (((k : ℝ) - 2 * m) ^ 2 * binHalf (4 * m) k)) :=
        Finset.sum_le_sum key
    _ = (1 / 16) * 1 + (1 / (16 * m)) * m := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_binHalf, hV m]
    _ = 1 / 8 := by field_simp; ring

end LPW
end DyckCert
