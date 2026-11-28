/-
The kernel `K = K_{a,b}` from the left reveal height to the
right one contracts Lipschitz constants by `a/b`, is self-adjoint for the common law of
`H_a` and `H_b` (reverse–complement symmetry), and preserves centring.
-/
import Dyckcert.SpectralGap.GapTwelve.Lipschitz
namespace DyckCert
namespace GapTwelve

open Finset

variable {n : ℕ}

/-- **Composite contraction**: `Lip(K_{i,j} ψ) ≤ ((2n−j)/(2n−i)) Lip(ψ)` (paper: the
product of the factors `(r−1)/r` telescopes). -/
theorem lip_Kop (j : ℕ) (hj : j < 2 * n) {ψ : ℤ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hψ : IsLipAt n j ψ L) :
    ∀ d i : ℕ, i + d = j →
      IsLipAt n i (Kop n i j ψ) (L * ((2 * n - j : ℕ) : ℝ) / ((2 * n - i : ℕ) : ℝ)) := by
  intro d
  induction d with
  | zero =>
    intro i hi
    rw [Nat.add_zero] at hi
    subst hi
    have hr : ((2 * n - i : ℕ) : ℝ) ≠ 0 := by
      have : 0 < 2 * n - i := by omega
      positivity
    intro x y
    rw [Kop_self, Kop_self, mul_div_assoc, div_self hr, mul_one]
    exact hψ x y
  | succ d ih =>
    intro i hi
    have hIH := ih (i + 1) (by omega)
    have hpos : (0 : ℝ) < ((2 * n - (i + 1) : ℕ) : ℝ) := by
      have : 0 < 2 * n - (i + 1) := by omega
      exact_mod_cast this
    have hstep := lip_one_step i (by omega)
      (L := L * ((2 * n - j : ℕ) : ℝ) / ((2 * n - (i + 1) : ℕ) : ℝ)) (by positivity) hIH
    have hK : Kop n i j ψ = Kop n i (i + 1) (Kop n (i + 1) j ψ) :=
      funext (Kop_comp i j (by omega) ψ)
    rw [hK]
    refine isLipAt_congr ?_ hstep
    have e : ((2 * n - i : ℕ) : ℝ) = ((2 * n - (i + 1) : ℕ) : ℝ) + 1 := by
      rw [show 2 * n - i = (2 * n - (i + 1)) + 1 by omega]
      push_cast
      ring
    rw [e]
    field_simp
    ring

lemma height_le_self (w : Fin (2 * n) → Bool) : ∀ k : ℕ, k ≤ 2 * n → height n w k ≤ k
  | 0 => fun _ => by simp [height_zero]
  | k + 1 => fun hk => by
    rw [height_succ n w k (by omega)]
    have := height_le_self w k (by omega)
    split_ifs <;> push_cast <;> omega

/-- Heights are between `0` and the number of letters read. -/
lemma hgt_le (k : ℕ) (hk : k ≤ 2 * n) (x : DyckWordN n) : hgt n k x ≤ k :=
  height_le_self x.1 k hk

lemma hgt_nonneg (k : ℕ) (hk : k ≤ 2 * n) (x : DyckWordN n) : 0 ≤ hgt n k x := x.2.1 k hk

/-- Reverse–complement exchanges `H_a` and `H_b` when `a + b = 2n`. -/
lemma hgt_rcDyck (a b : ℕ) (hab : a + b = 2 * n) (x : DyckWordN n) :
    hgt n b (Marginals.rcDyck n x) = hgt n a x := by
  unfold hgt Marginals.rcDyck
  simp only
  rw [Marginals.height_rcWord, show 2 * n - b = a by omega, x.2.2, sub_zero]

/-- Lipschitz bounds transfer between `H_a` and `H_b`. -/
lemma isLipAt_swap (a b : ℕ) (hab : a + b = 2 * n) {ψ : ℤ → ℝ} {L : ℝ}
    (hψ : IsLipAt n a ψ L) : IsLipAt n b ψ L := by
  intro x y
  have := hψ (Marginals.rcDyck n x) (Marginals.rcDyck n y)
  have ha : a + b = 2 * n := hab
  rw [hgt_rcDyck b a (by omega) x, hgt_rcDyck b a (by omega) y] at this
  exact this

end GapTwelve
end DyckCert
