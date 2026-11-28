/-
The correlation bound `CorrBound` (paper eq. `eq:allcutcorr`, upper
bound), by multiplying the one-step bounds along the Markov chain of heights:
`ρ_{kl}² = ∏_{m=k}^{l-1} ((m−1)(ℓ−m−2)) / ((m+1)(ℓ−m))`.
-/
import Dyckcert.SpectralGap.AllCutFrame.OneStep
import Dyckcert.SpectralGap.AllCutFrame.Splice
import Dyckcert.SpectralGap.AllCutFrame.Schur
namespace DyckCert
namespace ACF

open Finset

variable {n : ℕ}

/-- `ρ_{kl}² = k(k−1)(ℓ−l)(ℓ−l−1) / (l(l−1)(ℓ−k)(ℓ−k−1))`. -/
noncomputable def rho2 (N k l : ℕ) : ℝ :=
  ((k : ℝ) * ((k : ℝ) - 1) * ((N : ℝ) - l) * ((N : ℝ) - l - 1)) /
    ((l : ℝ) * ((l : ℝ) - 1) * ((N : ℝ) - k) * ((N : ℝ) - k - 1))

lemma rho2_self (N l : ℕ) (hl2 : 2 ≤ l) (hl : l + 2 ≤ N) : rho2 N l l = 1 := by
  unfold rho2
  have hL : (2 : ℝ) ≤ l := by exact_mod_cast hl2
  have hLN : (l : ℝ) + 2 ≤ N := by exact_mod_cast hl
  have : (l : ℝ) * ((l : ℝ) - 1) * ((N : ℝ) - l) * ((N : ℝ) - l - 1) ≠ 0 := by
    have h1 : 0 < (l : ℝ) * ((l : ℝ) - 1) := by nlinarith
    have h2 : 0 < ((N : ℝ) - l) * ((N : ℝ) - l - 1) := by nlinarith
    have : (l : ℝ) * ((l : ℝ) - 1) * ((N : ℝ) - l) * ((N : ℝ) - l - 1)
        = ((l : ℝ) * ((l : ℝ) - 1)) * (((N : ℝ) - l) * ((N : ℝ) - l - 1)) := by ring
    rw [this]; exact (mul_pos h1 h2).ne'
  exact div_self this

lemma rho2_step (N k l : ℕ) (hk2 : 2 ≤ k) (hkl : k < l) (hl : l + 2 ≤ N) :
    ((N : ℝ) - k - 2) / ((N : ℝ) - k) * (((k : ℝ) - 1) / ((k : ℝ) + 1)) * rho2 N (k + 1) l
      = rho2 N k l := by
  unfold rho2
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hKL : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
  have hLN : (l : ℝ) + 2 ≤ N := by exact_mod_cast hl
  have a1 : (k : ℝ) ≠ 0 := by linarith
  have a2 : (k : ℝ) - 1 ≠ 0 := by linarith
  have a3 : (k : ℝ) + 1 ≠ 0 := by linarith
  have a4 : (N : ℝ) - k ≠ 0 := by linarith
  have a5 : (N : ℝ) - k - 1 ≠ 0 := by linarith
  have a6 : (N : ℝ) - k - 2 ≠ 0 := by linarith
  have b1 : (l : ℝ) ≠ 0 := by linarith
  have b2 : (l : ℝ) - 1 ≠ 0 := by linarith
  have c1 : (N : ℝ) - ((k : ℝ) + 1) ≠ 0 := by linarith
  have c2 : (N : ℝ) - ((k : ℝ) + 1) - 1 ≠ 0 := by linarith
  have c3 : (k : ℝ) + 1 - 1 ≠ 0 := by linarith
  push_cast
  field_simp
  ring

/-- **The chain**: multiply the one-step bounds from `k` up to `l`. -/
lemma chain (l : ℕ) (hl : l + 2 ≤ 2 * n) (g : DyckWordN n → ℝ)
    (hg : Meas (fun y : DyckWordN n => height n y.1 l) g) (hg0 : ∑ x, g x = 0) :
    ∀ d k : ℕ, k + d = l → 2 ≤ k →
      ∑ x, condAvg n (fun y : DyckWordN n => height n y.1 k) g x ^ 2
        ≤ rho2 (2 * n) k l * ∑ x, g x ^ 2 := by
  intro d
  induction d with
  | zero =>
    intro k hk hk2
    have hkl : k = l := by omega
    subst hkl
    rw [rho2_self (2 * n) k hk2 hl, one_mul]
    exact le_of_eq (Finset.sum_congr rfl fun x _ => by rw [condAvg_of_meas _ hg x])
  | succ d ih =>
    intro k hk hk2
    have ih' := ih (k + 1) (by omega) (by omega)
    set g1 := condAvg n (fun y : DyckWordN n => height n y.1 (k + 1)) g with hg1
    have hmk : ∀ x, condAvg n (fun y : DyckWordN n => height n y.1 k) g x
        = condAvg n (fun y : DyckWordN n => height n y.1 k) g1 x :=
      fun x => (markov k l (by omega) (by omega) g hg x).symm
    have hg1m : Meas (fun y : DyckWordN n => height n y.1 (k + 1)) g1 := condAvg_meas _ g
    have hg10 : ∑ x, g1 x = 0 := by rw [hg1, sum_condAvg']; exact hg0
    have hos := one_step k (by omega) (by omega) g1 hg1m hg10
    have hσ0 : 0 ≤ (((2 * n : ℕ) : ℝ) - k - 2) / (((2 * n : ℕ) : ℝ) - k) *
        (((k : ℝ) - 1) / ((k : ℝ) + 1)) := by
      have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      have hKN : (k : ℝ) + 3 ≤ ((2 * n : ℕ) : ℝ) := by
        have : k + 3 ≤ 2 * n := by omega
        exact_mod_cast this
      apply mul_nonneg <;> apply div_nonneg <;> linarith
    calc ∑ x, condAvg n (fun y : DyckWordN n => height n y.1 k) g x ^ 2
        = ∑ x, condAvg n (fun y : DyckWordN n => height n y.1 k) g1 x ^ 2 := by
          simp only [hmk]
      _ ≤ _ := hos
      _ ≤ (((2 * n : ℕ) : ℝ) - k - 2) / (((2 * n : ℕ) : ℝ) - k) *
            (((k : ℝ) - 1) / ((k : ℝ) + 1)) * (rho2 (2 * n) (k + 1) l * ∑ x, g x ^ 2) :=
          mul_le_mul_of_nonneg_left ih' hσ0
      _ = rho2 (2 * n) k l * ∑ x, g x ^ 2 := by
          rw [← mul_assoc, rho2_step (2 * n) k l hk2 (by omega) hl]

/-- **The correlation bound** (paper eq. `eq:allcutcorr`, upper bound). -/
theorem corrBound (n : ℕ) : CorrBound n := by
  intro k l hk2 hkl hl g hg hg0
  have h := chain l hl g hg hg0 (l - k) k (by omega) hk2
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hKL : (k : ℝ) ≤ l := by exact_mod_cast hkl
  have hLN : (l : ℝ) + 2 ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast hl
  have hD : 0 < (l : ℝ) * ((l : ℝ) - 1) * (((2 * n : ℕ) : ℝ) - k) *
      (((2 * n : ℕ) : ℝ) - k - 1) := by
    have h1 : 0 < (l : ℝ) * ((l : ℝ) - 1) := by nlinarith
    have h2 : 0 < (((2 * n : ℕ) : ℝ) - k) * (((2 * n : ℕ) : ℝ) - k - 1) := by nlinarith
    have : (l : ℝ) * ((l : ℝ) - 1) * (((2 * n : ℕ) : ℝ) - k) * (((2 * n : ℕ) : ℝ) - k - 1)
        = ((l : ℝ) * ((l : ℝ) - 1)) *
          ((((2 * n : ℕ) : ℝ) - k) * (((2 * n : ℕ) : ℝ) - k - 1)) := by ring
    rw [this]; exact mul_pos h1 h2
  unfold rho2 at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hD] at h
  linarith

end ACF
end DyckCert
