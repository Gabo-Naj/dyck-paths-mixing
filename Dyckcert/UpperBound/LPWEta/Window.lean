/-
LPW Lemma 20.4, input (b): `CentralRatio`, from the central constant (Stirling) and the
telescoping ratio bounds, with window `J = ⌊√(16m)⌋` and step factor `q = 1 − J²/m²`,
so `q^j ≥ 1 − J³/m² ≥ 39/40` once `m ≥ 6553600`.
-/
import Dyckcert.UpperBound.LPWEta.Central
import Dyckcert.UpperBound.LPWEta.Ratio
namespace DyckCert
namespace LPW

open Finset

lemma ratio_combine {P0 B0 P B c : ℝ} (hB0 : 0 < B0) (hB : 0 ≤ B)
    (hc : 39 / 40 ≤ c) (h1 : c * P0 * B ≤ P * B0) (h2 : 39 / 40 * B0 ≤ P0) :
    15 / 16 * B ≤ P := by
  have h3 : (39 / 40) * ((39 / 40) * B0) * B ≤ c * P0 * B := by
    apply mul_le_mul_of_nonneg_right _ hB
    exact mul_le_mul hc h2 (by positivity) (by linarith)
  have h4 : ((39 / 40) ^ 2 * B) * B0 ≤ P * B0 := by nlinarith
  have h5 := le_of_mul_le_mul_right h4 hB0
  nlinarith

/-- Arithmetic of the window `J = ⌊√(16m)⌋` for `m ≥ 6553600`. -/
lemma window_facts {m : ℕ} (hm : 6553600 ≤ m) :
    Nat.sqrt (16 * m) ≤ m ∧ m ≤ Nat.sqrt (16 * m) * Nat.sqrt (16 * m) ∧
      40 * Nat.sqrt (16 * m) ^ 3 ≤ m ^ 2 := by
  set J := Nat.sqrt (16 * m)
  have hJ1 : J * J ≤ 16 * m := Nat.sqrt_le (16 * m)
  have hJ2 : 16 * m < (J + 1) * (J + 1) := Nat.lt_succ_sqrt (16 * m)
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have h1 : (J * J) ^ 3 ≤ (16 * m) ^ 3 := Nat.pow_le_pow_left hJ1 3
    have h2 : 1600 * (16 * m) ^ 3 ≤ m ^ 4 := by
      have : 1600 * (16 * m) ^ 3 = 6553600 * m ^ 3 := by ring
      rw [this, show m ^ 4 = m * m ^ 3 by ring]
      exact Nat.mul_le_mul_right _ hm
    have h3 : (40 * J ^ 3) ^ 2 ≤ (m ^ 2) ^ 2 := by
      have : (40 * J ^ 3) ^ 2 = 1600 * (J * J) ^ 3 := by ring
      rw [this, show (m ^ 2) ^ 2 = m ^ 4 by ring]
      calc 1600 * (J * J) ^ 3 ≤ 1600 * (16 * m) ^ 3 := Nat.mul_le_mul_left _ h1
        _ ≤ m ^ 4 := h2
    nlinarith

/-- **(b) proved.** -/
theorem centralRatio : CentralRatio := by
  obtain ⟨M0, hM0⟩ := central_const
  refine ⟨max M0 6553600, fun m hm k hk4 hkr hkl => ?_⟩
  have hmM0 : M0 ≤ m := le_trans (le_max_left _ _) hm
  have hmbig : 6553600 ≤ m := le_trans (le_max_right _ _) hm
  obtain ⟨hJm, hJsq, hJ3⟩ := window_facts hmbig
  set J := Nat.sqrt (16 * m)
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hJmR : (J : ℝ) ≤ m := by exact_mod_cast hJm
  have hJsqR : (m : ℝ) ≤ (J : ℝ) ^ 2 := by rw [sq]; exact_mod_cast hJsq
  have hJ3R : 40 * (J : ℝ) ^ 3 ≤ (m : ℝ) ^ 2 := by exact_mod_cast hJ3
  set q : ℝ := 1 - (J : ℝ) ^ 2 / (m : ℝ) ^ 2 with hqdef
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hJ2m2 : (J : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hJmR 2
  have hfrac : (J : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤ 1 := (div_le_one hm2).2 hJ2m2
  have hq0 : 0 ≤ q := by rw [hqdef]; linarith
  have hq1 : q ≤ 1 := by rw [hqdef]; linarith [div_nonneg (sq_nonneg (J : ℝ)) hm2.le]
  have hqneg : q * (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 - (J : ℝ) ^ 2 := by
    rw [hqdef, sub_mul, div_mul_cancel₀ _ hm2.ne']; ring_nf; exact le_rfl
  have hqpos : q * m ≤ m - 1 := by
    have : q * m = m - (J : ℝ) ^ 2 / m := by
      rw [hqdef]; field_simp
    rw [this]
    have : 1 ≤ (J : ℝ) ^ 2 / m := (one_le_div hm0).2 hJsqR
    linarith
  have hqpow : ∀ j : ℕ, j ≤ J → 39 / 40 ≤ q ^ j := by
    intro j hj
    have h1 : q ^ J ≤ q ^ j := pow_le_pow_of_le_one hq0 hq1 hj
    have h2 : 1 + (J : ℝ) * (-((J : ℝ) ^ 2 / (m : ℝ) ^ 2)) ≤ q ^ J := by
      have := one_add_mul_le_pow (a := -((J : ℝ) ^ 2 / (m : ℝ) ^ 2)) (by linarith) J
      have e : q = 1 + -((J : ℝ) ^ 2 / (m : ℝ) ^ 2) := by rw [hqdef]; ring
      rw [e]; exact this
    have h3 : (J : ℝ) * ((J : ℝ) ^ 2 / (m : ℝ) ^ 2) ≤ 1 / 40 := by
      rw [mul_div_assoc', div_le_iff₀ hm2]; nlinarith
    nlinarith
  have hB0 : 0 < binHalf (4 * m) (2 * m) := by
    unfold binHalf
    have : 0 < (4 * m).choose (2 * m) := Nat.choose_pos (by omega)
    positivity
  have hP0 : 0 ≤ poi (m : ℝ) m := poi_nonneg (Nat.cast_nonneg m) m
  have hc0 := hM0 m hmM0
  have hB := binHalf_nonneg (4 * m) k
  rcases le_or_gt (2 * m) k with h | h
  · -- right half: `k = 2m + j`
    obtain ⟨j, rfl⟩ : ∃ j, k = 2 * m + j := ⟨k - 2 * m, by omega⟩
    have hjJ : j ≤ J := by omega
    have hside := pos_side hm1 hq0 hqpos j (by omega)
    have hps : poiShift m (2 * m + j) = poi m (m + j) := by
      unfold poiShift; rw [if_pos (by omega), show 2 * m + j - m = m + j by omega]
    rw [hps]
    exact ratio_combine hB0 hB (hqpow j hjJ) hside hc0
  · -- left half: `k = 2m − j`
    obtain ⟨j, hj, rfl⟩ : ∃ j, j ≤ m ∧ k = 2 * m - j := ⟨2 * m - k, by omega, by omega⟩
    have hjJ : j ≤ J := by omega
    have hside := neg_side hm1 hJm hq0 hqneg j hjJ
    have hps : poiShift m (2 * m - j) = poi m (m - j) := by
      unfold poiShift; rw [if_pos (by omega), show 2 * m - j - m = m - j by omega]
    rw [hps]
    exact ratio_combine hB0 hB (hqpow j hjJ) hside hc0

end LPW
end DyckCert
