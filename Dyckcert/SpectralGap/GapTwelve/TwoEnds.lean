/-
Step (2), conclusion (paper §"The two ends carry different information"):
centred functions of the two reveals satisfy `|E[uv]| ≤ (1/3) √(E[u²] E[v²])`.
-/
import Dyckcert.SpectralGap.GapTwelve.Ends
import Dyckcert.SpectralGap.GapTwelve.Assembly
namespace DyckCert
namespace GapTwelve

open Finset

variable {n : ℕ}

/-- The left reveal through the `m`-th up-step lies within the first `2m` letters. -/
lemma prefixKey_dependsBelow (m : ℕ) (hm : m ≤ n) (x y : DyckWordN n)
    (h : ∀ i : Fin (2 * n), (i : ℕ) < 2 * m → x.1 i = y.1 i) :
    prefixKey n m x = prefixKey n m y := by
  have hL := Marginals.prefLen_le_two_mul n m x hm
  have hL2 := Marginals.prefLen_le_length n m x hm
  refine ((Marginals.prefixKey_eq_iff n m x y hm).mpr ?_).symm
  rw [Marginals.take_ofFn_eq_iff n _ y.1 x.1 hL2]
  intro i hi
  exact (h i (by omega)).symm

/-- The right reveal lies within the last `2m` letters. -/
lemma suffixKey_dependsAbove (m : ℕ) (hm : m ≤ n) (x y : DyckWordN n)
    (h : ∀ i : Fin (2 * n), 2 * n - 2 * m ≤ (i : ℕ) → x.1 i = y.1 i) :
    suffixKey n m x = suffixKey n m y := by
  rw [Marginals.suffixKey_eq_prefixKey_rcDyck, Marginals.suffixKey_eq_prefixKey_rcDyck]
  apply prefixKey_dependsBelow m hm
  intro i hi
  change rcWord n x.1 i = rcWord n y.1 i
  unfold rcWord
  rw [h (Fin.rev i) (by simp [Fin.val_rev]; omega)]

lemma sum_condAvg_sq_le {κ : Type*} [DecidableEq κ] (key : DyckWordN n → κ)
    (g : DyckWordN n → ℝ) : ∑ x, condAvg n key g x ^ 2 ≤ ∑ x, g x ^ 2 := by
  have h := sum_sq_sub_condAvg key g
  have h0 : 0 ≤ ∑ x, (g x - condAvg n key g x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- **The correlation bound**, for `m ≥ 1` and `4m ≤ n`. -/
theorem endsCorrelation (m : ℕ) (hm1 : 1 ≤ m) (hm : 4 * m ≤ n) : EndsCorrelation n m := by
  intro f hf
  set a := 2 * m with ha_def
  set b := 2 * n - 2 * m with hb_def
  have hab : a + b = 2 * n := by omega
  have ha : 1 ≤ a := by omega
  have hle : a ≤ b := by omega
  set u := condAvg n (prefixKey n m) f with hu_def
  set v := condAvg n (suffixKey n m) f with hv_def
  have hu : DependsBelow b u := fun x y h =>
    condAvg_congr _ f (prefixKey_dependsBelow m (by omega) x y fun i hi => h i (by omega))
  have hu' : DependsBelow a u := fun x y h =>
    condAvg_congr _ f (prefixKey_dependsBelow m (by omega) x y h)
  have hv : DependsAbove b v := fun x y _ h =>
    condAvg_congr _ f (suffixKey_dependsAbove m (by omega) x y h)
  set φ : ℤ → ℝ := fun h => avgOn n (univ.filter fun x => hgt n a x = h) u with hφ
  set ψ : ℤ → ℝ := fun h => avgOn n (univ.filter fun x => hgt n b x = h) v with hψ
  have hφx : ∀ x, condAvg n (hgt n a) u x = φ (hgt n a x) := fun x => rfl
  have hψx : ∀ x, condAvg n (hgt n b) v x = ψ (hgt n b x) := fun x => rfl
  -- the Markov property at the two cuts (paper eq. (height-cov))
  have h1 : ∑ x, u x * v x = ∑ x, φ (hgt n a x) * ψ (hgt n b x) := by
    rw [markov_cut b u v hu hv]
    simp only [hψx]
    rw [markov_cut a u (fun x => ψ (hgt n b x)) hu' (hgt_dependsAbove hle ψ),
      sum_mul_condAvg_comm]
    rfl
  rw [h1, ← cross_eq a b φ ψ]
  -- centring of `ψ`
  have hψc : ∑ x : DyckWordN n, ψ (hgt n a x) = 0 := by
    have := sum_swap_ab (n := n) a b hab (fun _ k => ψ k)
    rw [← this]
    simp only [← hψx]
    rw [TwoEnded.sum_condAvg, hv_def, TwoEnded.sum_condAvg, hf]
  have hK := Kop_norm a b hab ha hle ψ hψc
  have hcs := ip_cs (hgt n a) φ (Kop n a b ψ)
  have hφφ : ip (hgt n a) φ φ ≤ ∑ x, u x ^ 2 := by
    unfold ip
    have := sum_condAvg_sq_le (hgt n a) u
    simp only [hφx, sq] at this ⊢
    exact this
  have hψψ : ip (hgt n a) ψ ψ ≤ ∑ x, v x ^ 2 := by
    unfold ip
    have e := sum_swap_ab (n := n) a b hab (fun _ k => ψ k * ψ k)
    rw [← e]
    have := sum_condAvg_sq_le (hgt n b) v
    simp only [hψx, sq] at this ⊢
    exact this
  have hθ : ((a : ℝ) / b) ^ 2 ≤ 1 / 9 := by
    have hb0 : (0 : ℝ) < b := by have : 0 < b := by omega
                                 exact_mod_cast this
    have h3 : (a : ℝ) / b ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hb0 (by norm_num)]
      have : 3 * a ≤ b := by omega
      have h' : ((3 * a : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
      push_cast at h'
      linarith
    have h0 : (0 : ℝ) ≤ (a : ℝ) / b := by positivity
    nlinarith
  have hA0 : 0 ≤ ip (hgt n a) φ φ := ip_self_nonneg _ _
  have hB0 : 0 ≤ ip (hgt n a) ψ ψ := ip_self_nonneg _ _
  have hU0 : 0 ≤ ∑ x, u x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV0 : 0 ≤ ∑ x, v x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold ip at hcs hK hA0 hB0 hφφ hψψ
  set P := ∑ x : DyckWordN n, φ (hgt n a x) * Kop n a b ψ (hgt n a x)
  set A := ∑ x : DyckWordN n, φ (hgt n a x) * φ (hgt n a x)
  set B := ∑ x : DyckWordN n, ψ (hgt n a x) * ψ (hgt n a x)
  set KK := ∑ x : DyckWordN n, Kop n a b ψ (hgt n a x) * Kop n a b ψ (hgt n a x)
  have hKK0 : 0 ≤ KK := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have s1 : P ^ 2 ≤ A * (1 / 9 * B) := by
    calc P ^ 2 ≤ A * KK := hcs
      _ ≤ A * (((a : ℝ) / b) ^ 2 * B) := mul_le_mul_of_nonneg_left hK hA0
      _ ≤ A * (1 / 9 * B) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hθ hB0) hA0
  have s2 : A * B ≤ (∑ x, u x ^ 2) * (∑ x, v x ^ 2) := mul_le_mul hφφ hψψ hB0 hU0
  linarith

/-- For `m = 0` both reveals are empty and the bound is automatic. -/
theorem endsCorrelation_zero : EndsCorrelation n 0 := by
  intro f hf
  have hkey : ∀ x : DyckWordN n, prefixKey n 0 x = ∅ := by
    intro x
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    simp only [prefixKey, mem_filter, mem_univ, true_and] at hi
    have := Cliques.upRank_pos n x i hi.1
    omega
  have hu : ∀ x, condAvg n (prefixKey n 0) f x = 0 := by
    intro x
    simp only [condAvg, avgOn, hkey, Finset.filter_true, hf, zero_div]
  simp [hu]

end GapTwelve
end DyckCert
