/-
LPW Lemma 20.4, the `j`-dependence: telescoping consecutive ratios.

For `k = 2m ± j` in the central window, the Gaussian factors `e^{−j²/2m}` of
`P{Y = k}` and `P{Ψ + m = k}` cancel to first order; one-sidedly, each step loses at most a
factor `q = 1 − J²/m²`:
* right side: `(m/(m+i)) / ((2m−i+1)/(2m+i)) ≥ 1 − 1/m ≥ q`;
* left side:  `((m−i+1)/m) / ((2m−i+1)/(2m+i)) ≥ 1 − J²/m² = q` for `i ≤ J ≤ m`.
-/
import Dyckcert.UpperBound.LPWEta.Reduce
namespace DyckCert
namespace LPW

open Finset

lemma poi_succ (lam : ℝ) (k : ℕ) : poi lam (k + 1) = poi lam k * (lam / (k + 1)) := by
  unfold poi
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

lemma binHalf_succ (N k : ℕ) (hk : k ≤ N) :
    binHalf N (k + 1) * ((k : ℝ) + 1) = binHalf N k * ((N : ℝ) - k) := by
  unfold binHalf
  have h := Nat.choose_succ_right_eq N k
  have h' : ((N.choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) = (N.choose k : ℝ) * ((N : ℝ) - k) := by
    have : ((N.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((N.choose k * (N - k) : ℕ) : ℝ) := by
      rw [h]
    push_cast [Nat.cast_sub hk] at this
    exact this
  rw [div_mul_eq_mul_div, h']
  ring

/-- Right half of the window: `q^j P{Ψ=m} P{Y=2m+j} ≤ P{Ψ=m+j} P{Y=2m}`. -/
lemma pos_side {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq0 : 0 ≤ q) (hq : q * m ≤ m - 1) :
    ∀ j : ℕ, j ≤ 2 * m →
      q ^ j * poi m m * binHalf (4 * m) (2 * m + j) ≤ poi m (m + j) * binHalf (4 * m) (2 * m) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hjm : (j : ℝ) + 1 ≤ 2 * m := by exact_mod_cast hj
    have hB := binHalf_succ (4 * m) (2 * m + j) (by omega)
    rw [show 2 * m + (j + 1) = 2 * m + j + 1 by ring, show m + (j + 1) = m + j + 1 by ring,
      poi_succ]
    push_cast at hB ⊢
    have hP0 : 0 ≤ poi (m : ℝ) m := poi_nonneg (Nat.cast_nonneg m) m
    have hB0 : 0 ≤ binHalf (4 * m) (2 * m) := binHalf_nonneg _ _
    have hPj : 0 ≤ poi (m : ℝ) (m + j) := poi_nonneg (Nat.cast_nonneg m) _
    have hBj : 0 ≤ binHalf (4 * m) (2 * m + j) := binHalf_nonneg _ _
    set B := binHalf (4 * m) (2 * m + j)
    set B1 := binHalf (4 * m) (2 * m + j + 1)
    set P := poi (m : ℝ) (m + j)
    have hX : (0 : ℝ) < 2 * m + j + 1 := by positivity
    have hB1 : B1 = B * (2 * m - j) / (2 * m + j + 1) := by
      rw [eq_div_iff hX.ne']
      linear_combination hB
    have key : q * (2 * m - j) / (2 * m + j + 1) ≤ (m : ℝ) / (m + j + 1) := by
      rw [div_le_div_iff₀ hX (by positivity)]
      have hZ : 0 ≤ (2 * (m : ℝ) - j) * (m + j + 1) := mul_nonneg (by linarith) (by positivity)
      have hpoly : ((m : ℝ) - 1) * ((2 * m - j) * (m + j + 1)) ≤ m * (m * (2 * m + j + 1)) := by
        nlinarith [mul_nonneg (sub_nonneg.2 hm') (sq_nonneg ((j : ℝ) + 1))]
      have h1 : q * m * ((2 * m - j) * (m + j + 1)) ≤ (m - 1) * ((2 * m - j) * (m + j + 1)) :=
        mul_le_mul_of_nonneg_right hq hZ
      nlinarith
    rw [hB1, pow_succ]
    calc q ^ j * q * poi (m : ℝ) m * (B * (2 * m - j) / (2 * m + j + 1))
        = (q ^ j * poi (m : ℝ) m * B) * (q * (2 * m - j) / (2 * m + j + 1)) := by ring
      _ ≤ (P * binHalf (4 * m) (2 * m)) * ((m : ℝ) / (m + j + 1)) :=
          mul_le_mul ih' key (div_nonneg (mul_nonneg hq0 (by linarith)) hX.le) (by positivity)
      _ = P * ((m : ℝ) / (m + j + 1)) * binHalf (4 * m) (2 * m) := by ring

/-- Left half of the window: `q^j P{Ψ=m} P{Y=2m−j} ≤ P{Ψ=m−j} P{Y=2m}` for `j ≤ J ≤ m`,
`q m² ≤ m² − J²`. -/
lemma neg_side {m J : ℕ} (hm : 1 ≤ m) (hJ : J ≤ m) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : q * (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 - (J : ℝ) ^ 2) :
    ∀ j : ℕ, j ≤ J →
      q ^ j * poi m m * binHalf (4 * m) (2 * m - j) ≤ poi m (m - j) * binHalf (4 * m) (2 * m) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hjJ : (j : ℝ) + 1 ≤ J := by exact_mod_cast hj
    have hJm : (J : ℝ) ≤ m := by exact_mod_cast hJ
    have hP := poi_succ (m : ℝ) (m - (j + 1))
    rw [show m - (j + 1) + 1 = m - j by omega] at hP
    have hB := binHalf_succ (4 * m) (2 * m - (j + 1)) (by omega)
    rw [show 2 * m - (j + 1) + 1 = 2 * m - j by omega] at hB
    have hc1 : ((m - (j + 1) : ℕ) : ℝ) + 1 = m - j := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hc2 : ((2 * m - (j + 1) : ℕ) : ℝ) + 1 = 2 * m - j := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hc3 : ((4 * m : ℕ) : ℝ) - ((2 * m - (j + 1) : ℕ) : ℝ) = 2 * m + j + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hc1] at hP
    rw [hc2, hc3] at hB
    have hP0 : 0 ≤ poi (m : ℝ) m := poi_nonneg (Nat.cast_nonneg m) m
    have hB0 : 0 ≤ binHalf (4 * m) (2 * m) := binHalf_nonneg _ _
    have hPj : 0 ≤ poi (m : ℝ) (m - j) := poi_nonneg (Nat.cast_nonneg m) _
    have hBj : 0 ≤ binHalf (4 * m) (2 * m - j) := binHalf_nonneg _ _
    set B := binHalf (4 * m) (2 * m - j)
    set B1 := binHalf (4 * m) (2 * m - (j + 1))
    set P := poi (m : ℝ) (m - j)
    set P1 := poi (m : ℝ) (m - (j + 1))
    have hX : (0 : ℝ) < 2 * m + j + 1 := by positivity
    have hmj : (0 : ℝ) < m - j := by linarith
    have hm0 : (0 : ℝ) < m := by linarith
    have hB1 : B1 = B * (2 * m - j) / (2 * m + j + 1) := by
      rw [eq_div_iff hX.ne']
      linear_combination -hB
    have hP1 : P1 = P * ((m - j) / m) := by
      rw [hP]; field_simp
    have key : q * (2 * m - j) / (2 * m + j + 1) ≤ ((m : ℝ) - j) / m := by
      rw [div_le_div_iff₀ hX hm0]
      have h2mj : (m : ℝ) ≤ 2 * m - j := by linarith
      have hJ2 : ((j : ℝ) + 1) ^ 2 ≤ (J : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hjJ 2
      have ha : ((j : ℝ) + 1) ^ 2 * m ≤ (J : ℝ) ^ 2 * (2 * m - j) :=
        mul_le_mul hJ2 h2mj hm0.le (by positivity)
      have hb : q * (m : ℝ) ^ 2 * (2 * m - j) ≤ ((m : ℝ) ^ 2 - (J : ℝ) ^ 2) * (2 * m - j) :=
        mul_le_mul_of_nonneg_right hq (by linarith)
      have hpoly : ((m : ℝ) ^ 2 - (J : ℝ) ^ 2) * (2 * m - j) ≤ m * ((m - j) * (2 * m + j + 1)) := by
        nlinarith
      nlinarith
    rw [hB1, hP1, pow_succ]
    calc q ^ j * q * poi (m : ℝ) m * (B * (2 * m - j) / (2 * m + j + 1))
        = (q ^ j * poi (m : ℝ) m * B) * (q * (2 * m - j) / (2 * m + j + 1)) := by ring
      _ ≤ (P * binHalf (4 * m) (2 * m)) * (((m : ℝ) - j) / m) :=
          mul_le_mul ih' key (div_nonneg (mul_nonneg hq0 (by linarith)) hX.le)
            (by positivity)
      _ = P * (((m : ℝ) - j) / m) * binHalf (4 * m) (2 * m) := by ring

end LPW
end DyckCert
