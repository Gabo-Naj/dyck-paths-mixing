/-
The assembly step (3) of paper Appendix A, "A simpler linear spectral gap",
conditional on the three named inputs below (each is discharged in its own module).

Conventions: unnormalised sums over `DyckWordN n`, so `E[·]` ↦ `∑ x, ·`,
`Var f` ↦ `nrm2 n f` for centred `f`, and `𝓔(f)` ↦ `dirich n f`.
-/
import Dyckcert.SpectralGap.GapTwelve.Var
namespace DyckCert
namespace GapTwelve

open Finset

/-- **Paper eq. (ends), left half**: `(m+1) · E Var(f | X) ≤ 𝓔(f)`, where `X` is the
prefix through the `m`-th up-step (`prefixKey n m`).  Unnormalised. -/
def RevealLeft (n m : ℕ) : Prop :=
  ∀ f : DyckWordN n → ℝ,
    ((m : ℝ) + 1) * ∑ x, (f x - condAvg n (prefixKey n m) f x) ^ 2 ≤ dirich n f

/-- **Paper eq. (ends), right half**: the same for the suffix `Y` through the `m`-th
down-step counted from the right (`suffixKey n m`). -/
def RevealRight (n m : ℕ) : Prop :=
  ∀ f : DyckWordN n → ℝ,
    ((m : ℝ) + 1) * ∑ x, (f x - condAvg n (suffixKey n m) f x) ^ 2 ≤ dirich n f

/-- **Paper §"The two ends carry different information"**, the correlation bound
`|E[uv]| ≤ (1/3) √(E[u²] E[v²])` for `u = E[f|X]`, `v = E[f|Y]`, `f` centred,
stated in squared form. -/
def EndsCorrelation (n m : ℕ) : Prop :=
  ∀ f : DyckWordN n → ℝ, ∑ x, f x = 0 →
    9 * (∑ x, condAvg n (prefixKey n m) f x * condAvg n (suffixKey n m) f x) ^ 2
      ≤ (∑ x, condAvg n (prefixKey n m) f x ^ 2) * (∑ x, condAvg n (suffixKey n m) f x ^ 2)

/-- **Step (3), the assembly**: the two reveal bounds and the correlation bound give
`gap(L_n) ≥ n/12` as soon as `n < 4(m+1)`. -/
theorem gap_of_parts (n m : ℕ) (hm : n < 4 * (m + 1))
    (hL : RevealLeft n m) (hR : RevealRight n m) (hC : EndsCorrelation n m)
    (f : DyckWordN n → ℝ) (h0 : ∑ x, f x = 0) :
    (n : ℝ) / 12 * nrm2 n f ≤ dirich n f := by
  have hLf := hL f
  have hRf := hR f
  rw [sum_sq_sub_condAvg] at hLf hRf
  have hCf := hC f h0
  set u := condAvg n (prefixKey n m) f with hu
  set v := condAvg n (suffixKey n m) f with hv
  set F := ∑ x, f x ^ 2 with hF
  set A := ∑ x, u x ^ 2 with hA
  set B := ∑ x, v x ^ 2 with hB
  set C := ∑ x, u x * v x with hCdef
  have hfu : ∑ x, f x * u x = A := by
    rw [hA, hu, ← sum_condAvg_mul_condAvg]; simp only [sq]
  have hfv : ∑ x, f x * v x = B := by
    rw [hB, hv, ← sum_condAvg_mul_condAvg]; simp only [sq]
  have hsum : ∑ x, f x * (u x + v x) = A + B := by
    simp only [mul_add, Finset.sum_add_distrib, hfu, hfv]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq univ f (fun x => u x + v x)
  rw [hsum] at hCS
  have hexp : ∑ x, (u x + v x) ^ 2 = A + B + 2 * C := by
    have e : ∀ x, (u x + v x) ^ 2 = u x ^ 2 + v x ^ 2 + 2 * (u x * v x) := fun x => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  rw [hexp] at hCS
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun x _ => sq_nonneg _
  -- `2C ≤ (A+B)/3`
  have h2C : 2 * C ≤ (A + B) / 3 := by
    have hsq : (6 * C) ^ 2 ≤ (A + B) ^ 2 := by nlinarith [sq_nonneg (A - B)]
    have := sq_le_sq.mp hsq
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ A + B)] at this
    have h6 := le_abs_self (6 * C)
    linarith
  -- the two ends explain at most `4/3` of the variance
  have hAB : A + B ≤ 4 / 3 * F := by
    rcases eq_or_lt_of_le (add_nonneg hA0 hB0) with h | h
    · rw [← h]; linarith
    · have h1 : (A + B) * (A + B) ≤ (A + B) * (4 / 3 * F) := by
        nlinarith
      exact le_of_mul_le_mul_left h1 h
  have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have hkey : ((m : ℝ) + 1) * F / 3 ≤ dirich n f := by
    nlinarith
  have hn : (n : ℝ) / 12 ≤ ((m : ℝ) + 1) / 3 := by
    have : (n : ℝ) ≤ 4 * ((m : ℝ) + 1) := by exact_mod_cast hm.le
    linarith
  have hnrm : nrm2 n f = F := rfl
  rw [hnrm]
  calc (n : ℝ) / 12 * F ≤ ((m : ℝ) + 1) / 3 * F := mul_le_mul_of_nonneg_right hn hF0
    _ = ((m : ℝ) + 1) * F / 3 := by ring
    _ ≤ dirich n f := hkey

end GapTwelve
end DyckCert
