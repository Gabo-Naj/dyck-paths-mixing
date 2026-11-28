/-
The operator `K = K_{a,b}` has norm at most `a/b` on centred
functions of `H_a`.
-/
import Dyckcert.SpectralGap.GapTwelve.Power
namespace DyckCert
namespace GapTwelve

open Finset

variable {n : ℕ}

/-- `E[φ(H_a) · (Kψ)(H_a)] = E[φ(H_a) ψ(H_b)]`. -/
lemma cross_eq (a b : ℕ) (φ ψ : ℤ → ℝ) :
    ∑ x : DyckWordN n, φ (hgt n a x) * Kop n a b ψ (hgt n a x)
      = ∑ x : DyckWordN n, φ (hgt n a x) * ψ (hgt n b x) := by
  rw [sum_measurable_mul (hgt n a) (fun x => ψ (hgt n b x)) (fun x => φ (hgt n a x))
    (fun x y h => by simp only [h])]
  rfl

/-- Reverse–complement exchanges the roles of `H_a` and `H_b`. -/
lemma sum_swap_ab (a b : ℕ) (hab : a + b = 2 * n) (F : ℤ → ℤ → ℝ) :
    ∑ x : DyckWordN n, F (hgt n a x) (hgt n b x)
      = ∑ x : DyckWordN n, F (hgt n b x) (hgt n a x) := by
  rw [← Marginals.sum_rcDyck n (fun x => F (hgt n a x) (hgt n b x))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hgt_rcDyck a b hab x, hgt_rcDyck b a (by omega) x]

/-- `K` is self-adjoint for the law of `H_a`. -/
lemma Kop_selfAdj (a b : ℕ) (hab : a + b = 2 * n) :
    SelfAdj (hgt n a) (Kop n a b) := by
  intro φ ψ
  unfold ip
  rw [cross_eq]
  have h2 : ∑ x : DyckWordN n, Kop n a b φ (hgt n a x) * ψ (hgt n a x)
      = ∑ x : DyckWordN n, ψ (hgt n a x) * φ (hgt n b x) := by
    rw [← cross_eq a b ψ φ]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [h2, sum_swap_ab a b hab (fun h k => φ h * ψ k)]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- `K` preserves centring. -/
lemma Kop_centred (a b : ℕ) (hab : a + b = 2 * n) (ψ : ℤ → ℝ)
    (hψ : ∑ x : DyckWordN n, ψ (hgt n a x) = 0) :
    ∑ x : DyckWordN n, Kop n a b ψ (hgt n a x) = 0 := by
  have h := cross_eq (n := n) a b (fun _ => 1) ψ
  simp only [one_mul] at h
  rw [h]
  have := sum_swap_ab (n := n) a b hab (fun _ k => ψ k)
  rw [this, hψ]

lemma Kop_iterate_centred (a b : ℕ) (hab : a + b = 2 * n) (ψ : ℤ → ℝ)
    (hψ : ∑ x : DyckWordN n, ψ (hgt n a x) = 0) :
    ∀ N : ℕ, ∑ x : DyckWordN n, (Kop n a b)^[N] ψ (hgt n a x) = 0
  | 0 => hψ
  | N + 1 => by
    rw [Function.iterate_succ_apply']
    exact Kop_centred a b hab _ (Kop_iterate_centred a b hab ψ hψ N)

/-- `K` contracts the Lipschitz constant by `a/b`. -/
lemma Kop_lip (a b : ℕ) (hab : a + b = 2 * n) (ha : 1 ≤ a) (hle : a ≤ b) {ψ : ℤ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hψ : IsLipAt n a ψ L) :
    IsLipAt n a (Kop n a b ψ) (L * ((a : ℝ) / b)) := by
  have hb := isLipAt_swap a b hab hψ
  have h := lip_Kop b (by omega) hL hb (b - a) a (by omega)
  refine isLipAt_congr ?_ h
  rw [show 2 * n - b = a by omega, show 2 * n - a = b by omega]
  ring

lemma Kop_iterate_lip (a b : ℕ) (hab : a + b = 2 * n) (ha : 1 ≤ a) (hle : a ≤ b)
    {ψ : ℤ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hψ : IsLipAt n a ψ L) :
    ∀ N : ℕ, IsLipAt n a ((Kop n a b)^[N] ψ) (L * ((a : ℝ) / b) ^ N)
  | 0 => by simpa using hψ
  | N + 1 => by
    rw [Function.iterate_succ_apply']
    have h := Kop_lip a b hab ha hle (by positivity) (Kop_iterate_lip a b hab ha hle hL hψ N)
    refine isLipAt_congr ?_ h
    ring

/-- Every height function is Lipschitz with some constant. -/
lemma exists_lip (a : ℕ) (ψ : ℤ → ℝ) : ∃ L, 0 ≤ L ∧ IsLipAt n a ψ L := by
  refine ⟨∑ x : DyckWordN n, ∑ y : DyckWordN n, |ψ (hgt n a x) - ψ (hgt n a y)|,
    by positivity, fun x y => ?_⟩
  set L := ∑ x : DyckWordN n, ∑ y : DyckWordN n, |ψ (hgt n a x) - ψ (hgt n a y)|
  have hle : |ψ (hgt n a x) - ψ (hgt n a y)| ≤ L := by
    have h1 : |ψ (hgt n a x) - ψ (hgt n a y)|
        ≤ ∑ y' : DyckWordN n, |ψ (hgt n a x) - ψ (hgt n a y')| :=
      Finset.single_le_sum (f := fun y' => |ψ (hgt n a x) - ψ (hgt n a y')|)
        (fun _ _ => abs_nonneg _) (mem_univ y)
    have h2 : ∑ y' : DyckWordN n, |ψ (hgt n a x) - ψ (hgt n a y')| ≤ L :=
      Finset.single_le_sum (f := fun x' => ∑ y' : DyckWordN n, |ψ (hgt n a x') - ψ (hgt n a y')|)
        (fun _ _ => by positivity) (mem_univ x)
    linarith
  by_cases hxy : hgt n a x = hgt n a y
  · rw [hxy]; simp
  · have h1 : (1 : ℝ) ≤ |(hgt n a x : ℝ) - hgt n a y| := by
      have : (1 : ℤ) ≤ |hgt n a x - hgt n a y| := Int.one_le_abs (sub_ne_zero.mpr hxy)
      have h' : ((1 : ℤ) : ℝ) ≤ ((|hgt n a x - hgt n a y| : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at h'
      exact h'
    have hL0 : 0 ≤ L := by positivity
    nlinarith

/-- A centred `L`-Lipschitz function of `H_a` has `E[χ(H_a)²] ≤ M (L a)²`. -/
lemma ip_le_of_lip (a : ℕ) (ha : a ≤ 2 * n) {χ : ℤ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hχ : IsLipAt n a χ L) (hc : ∑ x : DyckWordN n, χ (hgt n a x) = 0) :
    ip (hgt n a) χ χ ≤ (Fintype.card (DyckWordN n) : ℝ) * (L * a) ^ 2 := by
  set M := (Fintype.card (DyckWordN n) : ℝ)
  have hM : 0 < M := by
    have : 0 < Fintype.card (DyckWordN n) := Fintype.card_pos_iff.mpr ⟨⟨_, mountain_isDyck n⟩⟩
    exact Nat.cast_pos.mpr this
  have hpt : ∀ x : DyckWordN n, |χ (hgt n a x)| ≤ L * a := by
    intro x
    have hsum : M * χ (hgt n a x) = ∑ y : DyckWordN n, (χ (hgt n a x) - χ (hgt n a y)) := by
      rw [Finset.sum_sub_distrib, hc, sub_zero, Finset.sum_const, nsmul_eq_mul]
      rfl
    have hb : ∀ y : DyckWordN n, |χ (hgt n a x) - χ (hgt n a y)| ≤ L * a := by
      intro y
      refine le_trans (hχ x y) (mul_le_mul_of_nonneg_left ?_ hL)
      have h1 := hgt_nonneg a ha x
      have h2 := hgt_le a ha x
      have h3 := hgt_nonneg a ha y
      have h4 := hgt_le a ha y
      have : |hgt n a x - hgt n a y| ≤ (a : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have h' : ((|hgt n a x - hgt n a y| : ℤ) : ℝ) ≤ ((a : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at h'
      exact h'
    have : M * |χ (hgt n a x)| ≤ M * (L * a) := by
      rw [← abs_of_pos hM, ← abs_mul, hsum, abs_of_pos hM]
      calc |∑ y : DyckWordN n, (χ (hgt n a x) - χ (hgt n a y))|
          ≤ ∑ y : DyckWordN n, |χ (hgt n a x) - χ (hgt n a y)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y : DyckWordN n, L * a := Finset.sum_le_sum fun y _ => hb y
        _ = M * (L * a) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact le_of_mul_le_mul_left this hM
  unfold ip
  calc ∑ x : DyckWordN n, χ (hgt n a x) * χ (hgt n a x)
      ≤ ∑ _x : DyckWordN n, (L * a) ^ 2 := Finset.sum_le_sum fun x _ => by
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hpt x) 2
    _ = M * (L * a) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

/-- **The norm of `K` on centred functions is at most `a/b`** (paper: "the norm of `K` on
centered functions is at most `1/3`"), in squared form. -/
theorem Kop_norm (a b : ℕ) (hab : a + b = 2 * n) (ha : 1 ≤ a) (hle : a ≤ b) (ψ : ℤ → ℝ)
    (hψ : ∑ x : DyckWordN n, ψ (hgt n a x) = 0) :
    ip (hgt n a) (Kop n a b ψ) (Kop n a b ψ) ≤ ((a : ℝ) / b) ^ 2 * ip (hgt n a) ψ ψ := by
  obtain ⟨L, hL, hψL⟩ := exists_lip (n := n) a ψ
  have hb : (0 : ℝ) < b := by have : 0 < b := by omega
                              exact_mod_cast this
  have hθ : (0 : ℝ) < (a : ℝ) / b := div_pos (by exact_mod_cast ha) hb
  refine norm_le_of_decay (Kop_selfAdj a b hab) ψ (pow_pos hθ 2)
    (C := (Fintype.card (DyckWordN n) : ℝ) * (L * a) ^ 2) fun N => ?_
  have h := ip_le_of_lip a (by omega) (by positivity) (Kop_iterate_lip a b hab ha hle hL hψL N)
    (Kop_iterate_centred a b hab ψ hψ N)
  refine le_trans h (le_of_eq ?_)
  ring

end GapTwelve
end DyckCert
