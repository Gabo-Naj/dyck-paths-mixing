/-
The one-step singular-value bound for the height chain (paper, proof of
Lemma `lem:allcutframe`: the squared singular value of the step `k → k+1` on centred
functions is `(k−1)(ℓ−k−2)/((k+1)(ℓ−k))`; only this upper bound is proved, and only the
degree-one eigenfunction `z = h(h+2)` is used).
-/
import Dyckcert.SpectralGap.AllCutFrame.Chen
import Dyckcert.SpectralGap.AllCutFrame.Ballot
namespace DyckCert
namespace ACF

open Finset

variable {n : ℕ}

/-! ## Transport along the reverse–complement involution -/

lemma condAvg_comp_invol (σ : DyckWordN n → DyckWordN n) (hσ : Function.Involutive σ)
    {κ : Type*} [DecidableEq κ] (key : DyckWordN n → κ) (f : DyckWordN n → ℝ)
    (x : DyckWordN n) :
    condAvg n (fun y => key (σ y)) (fun y => f (σ y)) x = condAvg n key f (σ x) := by
  simp only [condAvg, avgOn]
  have hsum : ∑ y ∈ univ.filter (fun y => key (σ y) = key (σ x)), f (σ y)
      = ∑ y ∈ univ.filter (fun y => key y = key (σ x)), f y := by
    refine Finset.sum_nbij' σ σ ?_ ?_ ?_ ?_ ?_
    · intro y hy; simpa using hy
    · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [hσ y]; exact hy
    · intro y _; exact hσ y
    · intro y _; exact hσ y
    · intro y _; rfl
  have hcard : (univ.filter (fun y => key (σ y) = key (σ x))).card
      = (univ.filter (fun y => key y = key (σ x))).card := by
    refine Finset.card_nbij' σ σ ?_ ?_ ?_ ?_
    · intro y hy; simpa using hy
    · intro y hy; simp only [Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_setOf_eq] at hy ⊢
      rw [hσ y]; exact hy
    · intro y _; exact hσ y
    · intro y _; exact hσ y
  rw [hsum, hcard]

lemma height_rcDyck (y : DyckWordN n) (j : ℕ) :
    height n (Marginals.rcDyck n y).1 j = height n y.1 (2 * n - j) := by
  show height n (rcWord n y.1) j = _
  rw [Marginals.height_rcWord, y.2.2, sub_zero]

/-- **Backward identity**: `E[z(H_k) | H_{k+1}] = (1 − 2/(k+1)) z(H_{k+1}) + 3`. -/
theorem backward_identity (k : ℕ) (hk : k + 1 ≤ 2 * n) (x : DyckWordN n) :
    condAvg n (fun y : DyckWordN n => height n y.1 (k + 1)) (fun y => zf (height n y.1 k)) x
      = (((k : ℝ) - 1) / ((k : ℝ) + 1)) * zf (height n x.1 (k + 1)) + 3 := by
  set σ := Marginals.rcDyck n
  set k' := 2 * n - (k + 1) with hk'
  have e1 : ∀ y : DyckWordN n, height n y.1 (k + 1) = height n (σ y).1 k' := by
    intro y; rw [height_rcDyck]; congr 1; omega
  have e2 : ∀ y : DyckWordN n, height n y.1 k = height n (σ y).1 (k' + 1) := by
    intro y; rw [height_rcDyck]; congr 1; omega
  have h := condAvg_comp_invol σ (Marginals.rcDyck_involutive n)
    (fun z : DyckWordN n => height n z.1 k') (fun z => zf (height n z.1 (k' + 1))) x
  have hr : (((2 * n : ℕ) : ℝ) - (k' : ℝ)) = (k : ℝ) + 1 := by
    rw [hk', Nat.cast_sub hk]; push_cast; ring
  calc condAvg n (fun y : DyckWordN n => height n y.1 (k + 1))
        (fun y => zf (height n y.1 k)) x
      = condAvg n (fun y : DyckWordN n => height n (σ y).1 k')
          (fun y => zf (height n (σ y).1 (k' + 1))) x := by
        congr 1
        · funext y; exact e1 y
        · funext y; rw [e2 y]
    _ = condAvg n (fun z : DyckWordN n => height n z.1 k')
          (fun z => zf (height n z.1 (k' + 1))) (σ x) := h
    _ = _ := forward_identity k' (by omega) (σ x)
    _ = _ := by
        rw [← e1 x, show (((2 * n : ℕ) : ℝ) - (k' : ℝ) - 2) = (k : ℝ) - 1 by linarith, hr]

/-- Conditioning is affine. -/
lemma condAvg_affine {κ : Type*} [DecidableEq κ] (key : DyckWordN n → κ)
    (g : DyckWordN n → ℝ) (α β : ℝ) (x : DyckWordN n) :
    condAvg n key (fun y => α * g y + β) x = α * condAvg n key g x + β := by
  simp only [condAvg, avgOn, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul]
  have hmem : x ∈ univ.filter (fun y => key y = key x) := by simp
  have hpos : (0 : ℝ) < ((univ.filter fun y => key y = key x).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨x, hmem⟩
  field_simp

/-- **One-step bound**: for every centred function `u` of `H_{m+1}`,
`‖E[u | H_m]‖² ≤ ((ℓ−m−2)/(ℓ−m)) ((m−1)/(m+1)) ‖u‖²`. -/
theorem one_step (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m + 2 ≤ 2 * n) (u : DyckWordN n → ℝ)
    (hu : Meas (fun y : DyckWordN n => height n y.1 (m + 1)) u) (hu0 : ∑ x, u x = 0) :
    ∑ x, condAvg n (fun y : DyckWordN n => height n y.1 m) u x ^ 2
      ≤ ((((2 * n : ℕ) : ℝ) - m - 2) / (((2 * n : ℕ) : ℝ) - m) *
          (((m : ℝ) - 1) / ((m : ℝ) + 1))) * ∑ x, u x ^ 2 := by
  set I : DyckWordN n → ℕ := fun y => TwoEnded.upCount n y.1 m with hI
  set J : DyckWordN n → ℕ := fun y => TwoEnded.upCount n y.1 (m + 1) with hJ
  have hHm : ∀ y : DyckWordN n, height n y.1 m = 2 * (I y : ℤ) - m :=
    fun y => height_eq_up y.1 m (by omega)
  have hHm1 : ∀ y : DyckWordN n, height n y.1 (m + 1) = 2 * (J y : ℤ) - (m + 1) := by
    intro y
    have := height_eq_up y.1 (m + 1) (by omega)
    rw [this]; push_cast; ring
  have hIJ : ∀ y, J y = I y ∨ J y = I y + 1 := by
    intro y
    have h1 := Marginals.upCount_succ_le n y.1 m
    have h2 := TwoEnded.upCount_mono n y.1 (show m ≤ m + 1 by omega)
    simp only [hI, hJ]
    omega
  have hkeyI : condAvg n I = condAvg n (fun y : DyckWordN n => height n y.1 m) := by
    funext f
    exact condAvg_congr_key I (fun y : DyckWordN n => height n y.1 m)
      (fun x y => by rw [hHm x, hHm y]; omega) f
  have hkeyJ : condAvg n J = condAvg n (fun y : DyckWordN n => height n y.1 (m + 1)) := by
    funext f
    exact condAvg_congr_key J (fun y : DyckWordN n => height n y.1 (m + 1))
      (fun x y => by rw [hHm1 x, hHm1 y]; omega) f
  set r : ℝ := ((2 * n : ℕ) : ℝ) - m with hr
  have hr2 : (2 : ℝ) ≤ r := by
    have : ((m + 2 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast hm2
    push_cast at this; rw [hr]; push_cast; linarith
  set α : ℝ := (((2 * n : ℕ) : ℝ) - m - 2) / (((2 * n : ℕ) : ℝ) - m) with hα
  set β : ℝ := ((m : ℝ) - 1) / ((m : ℝ) + 1) with hβ
  have hM : (0 : ℝ) < (Fintype.card (DyckWordN n) : ℝ) := by
    have : Nonempty (DyckWordN n) := ⟨(mountain_exists' n (by omega)).choose⟩
    exact_mod_cast Fintype.card_pos
  set M : ℝ := (Fintype.card (DyckWordN n) : ℝ) with hMdef
  -- the two-step map on `z`
  have hF : condAvg n (fun y : DyckWordN n => height n y.1 m)
      (fun y => zf (height n y.1 (m + 1)))
      = fun y => α * zf (height n y.1 m) + 3 := by
    funext y; exact forward_identity m (by omega) y
  have h2 : ∀ x : DyckWordN n, condAvg n (fun y : DyckWordN n => height n y.1 (m + 1))
      (condAvg n (fun y : DyckWordN n => height n y.1 m)
        (fun y => zf (height n y.1 (m + 1)))) x
      = α * β * zf (height n x.1 (m + 1)) + (3 * α + 3) := by
    intro x
    rw [hF, condAvg_affine, backward_identity m (by omega) x]
    ring
  set c : ℝ := (∑ x : DyckWordN n, zf (height n x.1 (m + 1))) / M with hc
  have hcM : ∑ x : DyckWordN n, zf (height n x.1 (m + 1)) = M * c := by
    rw [hc]; field_simp
  have hc1 : c * (1 - α * β) = 3 * α + 3 := by
    have hs := Finset.sum_congr rfl (fun x (_ : x ∈ (univ : Finset (DyckWordN n))) => h2 x)
    rw [sum_condAvg', sum_condAvg', Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcM] at hs
    have : M * (c * (1 - α * β)) = M * (3 * α + 3) := by rw [← hMdef] at hs; linarith
    exact mul_left_cancel₀ hM.ne' this
  set φ : ℕ → ℝ := fun j => zf (2 * (j : ℤ) - (m + 1)) - c with hφ
  have hφJ : ∀ y, φ (J y) = zf (height n y.1 (m + 1)) - c := by
    intro y; simp only [hφ, hHm1]
  have hφ0 : ∑ x, φ (J x) = 0 := by
    simp only [hφJ, Finset.sum_sub_distrib, hcM, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [← hMdef]; ring
  have hL : ∀ x, (m + 2) / 2 ≤ J x := by
    intro x
    have h0 := x.2.1 (m + 1) (by omega)
    rw [hHm1 x] at h0
    omega
  have hD : ∀ x, J x ≤ m + 1 := fun x => TwoEnded.upCount_le_self n x.1 (m + 1)
  have hmono : ∀ j, (m + 2) / 2 ≤ j → j < m + 1 → φ j < φ (j + 1) := by
    intro j hj _
    simp only [hφ, zf]
    have ht : (0 : ℝ) ≤ ((2 * (j : ℤ) - (m + 1) : ℤ) : ℝ) := by
      have : (0 : ℤ) ≤ 2 * (j : ℤ) - (m + 1) := by omega
      exact_mod_cast this
    push_cast at ht ⊢
    nlinarith
  have hκ : ∀ x : DyckWordN n, condAvg n J (condAvg n I (fun y => φ (J y))) x = α * β * φ (J x) := by
    intro x
    have e : (fun y => φ (J y)) = fun y => zf (height n y.1 (m + 1)) - c := funext hφJ
    rw [e, hkeyI, hkeyJ]
    have e2 : condAvg n (fun y : DyckWordN n => height n y.1 m)
        (fun y => zf (height n y.1 (m + 1)) - c)
        = fun y => 1 * condAvg n (fun y : DyckWordN n => height n y.1 m)
            (fun y => zf (height n y.1 (m + 1))) y + (-c) := by
      funext y; rw [condAvg_sub_const]; ring
    rw [e2, condAvg_affine, h2 x, hφJ x]
    linear_combination (-1 : ℝ) * hc1
  have hα0 : 0 ≤ α := div_nonneg (by rw [← hr]; linarith) (by rw [← hr]; linarith)
  have hα1 : α ≤ 1 := by rw [hα, div_le_one (by rw [← hr]; linarith)]; linarith
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hβ0 : 0 ≤ β := div_nonneg (by linarith) (by linarith)
  have hβ1 : β ≤ 1 := by rw [hβ, div_le_one (by linarith)]; linarith
  have hκ1 : α * β ≤ 1 := by nlinarith
  -- represent `u` as a function of `J`
  classical
  set ψ : ℕ → ℝ := fun j => if h : ∃ y, J y = j then u (Classical.choose h) else 0 with hψ
  have hψJ : ∀ y, ψ (J y) = u y := by
    intro y
    have h : ∃ z, J z = J y := ⟨y, rfl⟩
    simp only [hψ, dif_pos h]
    apply hu
    show height n (Classical.choose h).1 (m + 1) = height n y.1 (m + 1)
    rw [hHm1, hHm1, Classical.choose_spec h]
  have hψ0 : ∑ x, ψ (J x) = 0 := by simp only [hψJ]; exact hu0
  have hmain := one_step_abstract hIJ ((m + 2) / 2) (m + 1) hL hD φ hφ0 hmono (α * β) hκ1
    hκ ψ hψ0
  have e3 : (fun y => ψ (J y)) = u := funext hψJ
  rw [e3, hkeyI] at hmain
  simp only [hψJ] at hmain
  exact hmain

end ACF
end DyckCert
