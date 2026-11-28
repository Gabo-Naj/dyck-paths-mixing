/-
The EXACT correlation `ρ_{kl}` (paper eq. `eq:allcutcorr`).

`Chain.lean` proves the upper bound `ρ_{kl}² ≤ k(k−1)(ℓ−l)(ℓ−l−1)/(l(l−1)(ℓ−k)(ℓ−k−1))`
(`ACF.corrBound`).  Here we prove that the bound is attained by the centred degree-one
function `g = z(H_l) − E z(H_l)`, `z(h) = h(h+2)`, which is nonzero for `2 ≤ l ≤ ℓ−2`.
Consequently the supremum of the Rayleigh ratios `‖E[g | H_k]‖² / ‖g‖²` over nonzero
centred functions `g` of `H_l` is a maximum and equals the displayed value, both for the
squared ratio and for the norm ratio `ρ_{kl}` itself.
-/
import Dyckcert.SpectralGap.AllCutFrame.Chain
namespace DyckCert
namespace ACF

open Finset

variable {n : ℕ}

/-! ## The centred degree-one function -/

/-- `|D_n|` as a real number. -/
noncomputable def cardD (n : ℕ) : ℝ := (Fintype.card (DyckWordN n) : ℝ)

lemma cardD_pos (n : ℕ) : 0 < cardD n := by
  have : Nonempty (DyckWordN n) :=
    ⟨⟨fun i : Fin (2 * n) => decide ((i : ℕ) < n), mountain_isDyck n⟩⟩
  unfold cardD
  exact_mod_cast Fintype.card_pos

/-- `c_k = E z(H_k)`. -/
noncomputable def zMean (n k : ℕ) : ℝ :=
  (∑ y : DyckWordN n, zf (height n y.1 k)) / cardD n

/-- The centred function `z(H_k) − E z(H_k)`. -/
noncomputable def zCent (n k : ℕ) (x : DyckWordN n) : ℝ :=
  zf (height n x.1 k) - zMean n k

lemma zCent_meas (k : ℕ) : Meas (fun y : DyckWordN n => height n y.1 k) (zCent n k) := by
  intro x y h
  simp only [zCent, h]

lemma sum_zCent (k : ℕ) : ∑ x : DyckWordN n, zCent n k x = 0 := by
  simp only [zCent, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h := cardD_pos n
  unfold zMean
  unfold cardD at h ⊢
  field_simp
  ring

lemma sum_zf_eq (k : ℕ) :
    ∑ y : DyckWordN n, zf (height n y.1 k) = cardD n * zMean n k := by
  unfold zMean
  have h := cardD_pos n
  field_simp

/-- Forward coefficient `(ℓ−k−2)/(ℓ−k)`. -/
noncomputable def fwdC (n k : ℕ) : ℝ := (((2 * n : ℕ) : ℝ) - k - 2) / (((2 * n : ℕ) : ℝ) - k)

/-- Backward coefficient `(k−1)/(k+1)`. -/
noncomputable def bwdC (k : ℕ) : ℝ := ((k : ℝ) - 1) / ((k : ℝ) + 1)

/-- Means along the forward step: `c_{k+1} = α_k c_k + 3`. -/
lemma zMean_fwd (k : ℕ) (hk : k < 2 * n) : zMean n (k + 1) = fwdC n k * zMean n k + 3 := by
  have hs : ∑ y : DyckWordN n, zf (height n y.1 (k + 1))
      = ∑ y : DyckWordN n, (fwdC n k * zf (height n y.1 k) + 3) := by
    rw [← sum_condAvg' (fun y : DyckWordN n => height n y.1 k)]
    exact Finset.sum_congr rfl fun x _ => forward_identity k hk x
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, sum_zf_eq, sum_zf_eq] at hs
  have h := cardD_pos n
  have : cardD n * zMean n (k + 1) = cardD n * (fwdC n k * zMean n k + 3) := by
    unfold cardD at hs ⊢; linarith
  exact mul_left_cancel₀ h.ne' this

/-- Means along the backward step: `c_k = β_k c_{k+1} + 3`. -/
lemma zMean_bwd (k : ℕ) (hk : k + 1 ≤ 2 * n) : zMean n k = bwdC k * zMean n (k + 1) + 3 := by
  have hs : ∑ y : DyckWordN n, zf (height n y.1 k)
      = ∑ y : DyckWordN n, (bwdC k * zf (height n y.1 (k + 1)) + 3) := by
    rw [← sum_condAvg' (fun y : DyckWordN n => height n y.1 (k + 1))]
    exact Finset.sum_congr rfl fun x _ => backward_identity k hk x
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, sum_zf_eq, sum_zf_eq] at hs
  have h := cardD_pos n
  have : cardD n * zMean n k = cardD n * (bwdC k * zMean n (k + 1) + 3) := by
    unfold cardD at hs ⊢; linarith
  exact mul_left_cancel₀ h.ne' this

/-- Forward image of the centred function: `E[ẑ_{k+1} | H_k] = α_k ẑ_k`. -/
lemma fwd_cent (k : ℕ) (hk : k < 2 * n) (x : DyckWordN n) :
    condAvg n (fun y : DyckWordN n => height n y.1 k) (zCent n (k + 1)) x
      = fwdC n k * zCent n k x := by
  have e : zCent n (k + 1) = fun y => zf (height n y.1 (k + 1)) - zMean n (k + 1) := rfl
  rw [e, condAvg_sub_const, forward_identity k hk x, zMean_fwd k hk]
  simp only [zCent, fwdC]
  ring

/-- Backward image of the centred function: `E[ẑ_k | H_{k+1}] = β_k ẑ_{k+1}`. -/
lemma bwd_cent (k : ℕ) (hk : k + 1 ≤ 2 * n) (x : DyckWordN n) :
    condAvg n (fun y : DyckWordN n => height n y.1 (k + 1)) (zCent n k) x
      = bwdC k * zCent n (k + 1) x := by
  have e : zCent n k = fun y => zf (height n y.1 k) - zMean n k := rfl
  rw [e, condAvg_sub_const, backward_identity k hk x, zMean_bwd k hk]
  simp only [zCent, bwdC]
  ring

/-! ## Variances along the chain -/

/-- `V_k = ‖ẑ_k‖²` (unnormalised). -/
noncomputable def zVar (n k : ℕ) : ℝ := ∑ x : DyckWordN n, zCent n k x ^ 2

lemma zVar_nonneg (k : ℕ) : 0 ≤ zVar n k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Both one-step identities computed against `⟨ẑ_k, ẑ_{k+1}⟩`: `α_k V_k = β_k V_{k+1}`. -/
lemma zVar_step (k : ℕ) (hk : k < 2 * n) :
    fwdC n k * zVar n k = bwdC k * zVar n (k + 1) := by
  have h1 : ∑ x : DyckWordN n, zCent n (k + 1) x * zCent n k x = fwdC n k * zVar n k := by
    rw [sum_mul_meas (fun y : DyckWordN n => height n y.1 k) (zCent n (k + 1)) (zCent n k)
      (zCent_meas k)]
    simp only [fwd_cent k hk, zVar, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h2 : ∑ x : DyckWordN n, zCent n k x * zCent n (k + 1) x = bwdC k * zVar n (k + 1) := by
    rw [sum_mul_meas (fun y : DyckWordN n => height n y.1 (k + 1)) (zCent n k) (zCent n (k + 1))
      (zCent_meas (k + 1))]
    simp only [bwd_cent k hk, zVar, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [← h1, ← h2]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- `P(m) = m(m−1)(ℓ−m)(ℓ−m−1)`, so that `V_k ∝ P(k)`. -/
noncomputable def pW (N m : ℕ) : ℝ := (m : ℝ) * ((m : ℝ) - 1) * ((N : ℝ) - m) * ((N : ℝ) - m - 1)

lemma pW_pos (N m : ℕ) (hm : 2 ≤ m) (hmN : m + 2 ≤ N) : 0 < pW N m := by
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hMN : (m : ℝ) + 2 ≤ N := by exact_mod_cast hmN
  have h1 : 0 < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
  have h2 : 0 < ((N : ℝ) - m) * ((N : ℝ) - m - 1) := by nlinarith
  have : pW N m = ((m : ℝ) * ((m : ℝ) - 1)) * (((N : ℝ) - m) * ((N : ℝ) - m - 1)) := by
    unfold pW; ring
  rw [this]; exact mul_pos h1 h2

/-- Polynomial form of `zVar_step`: `P(k+1) V_k = P(k) V_{k+1}`. -/
lemma zVar_step_poly (k : ℕ) (hk : k < 2 * n) :
    pW (2 * n) (k + 1) * zVar n k = pW (2 * n) k * zVar n (k + 1) := by
  have h := zVar_step (n := n) k hk
  have hK : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hKN : (((2 * n : ℕ) : ℝ) - k) ≠ 0 := by
    have : (k : ℝ) + 1 ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast hk
    linarith
  unfold fwdC bwdC at h
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hKN hK] at h
  unfold pW
  simp only [Nat.cast_add, Nat.cast_one]
  linear_combination ((k : ℝ) * (((2 * n : ℕ) : ℝ) - k - 1)) * h

/-- **Variances along the chain**: `P(l) V_k = P(k) V_l` for `2 ≤ k ≤ l ≤ ℓ−2`. -/
lemma zVar_chain (k : ℕ) (hk2 : 2 ≤ k) :
    ∀ l : ℕ, k ≤ l → l + 2 ≤ 2 * n →
      pW (2 * n) l * zVar n k = pW (2 * n) k * zVar n l := by
  intro l hkl
  induction l, hkl using Nat.le_induction with
  | base => intro _; ring
  | succ l hkl ih =>
    intro hl
    have ih' := ih (by omega)
    have hs := zVar_step_poly (n := n) l (by omega)
    have hp : pW (2 * n) l ≠ 0 := (pW_pos (2 * n) l (by omega) (by omega)).ne'
    apply mul_left_cancel₀ hp
    linear_combination pW (2 * n) (l + 1) * ih' + pW (2 * n) k * hs

/-! ## The forward image of `ẑ_l` at an earlier cut -/

/-- `Q(m) = (ℓ−m)(ℓ−m−1)`. -/
noncomputable def qW (N m : ℕ) : ℝ := ((N : ℝ) - m) * ((N : ℝ) - m - 1)

lemma qW_pos (N m : ℕ) (hmN : m + 2 ≤ N) : 0 < qW N m := by
  have hMN : (m : ℝ) + 2 ≤ N := by exact_mod_cast hmN
  unfold qW; nlinarith

lemma condAvg_smul {κ : Type*} [DecidableEq κ] (key : DyckWordN n → κ)
    (g : DyckWordN n → ℝ) (a : ℝ) (x : DyckWordN n) :
    condAvg n key (fun y => a * g y) x = a * condAvg n key g x := by
  have h := condAvg_affine key g a 0 x
  simp only [add_zero] at h
  exact h

/-- **Forward iterate**: `Q(k) · E[ẑ_l | H_k] = Q(l) · ẑ_k` for `k ≤ l ≤ ℓ−2`. -/
lemma fwd_iter (l : ℕ) (hl : l + 2 ≤ 2 * n) :
    ∀ d k : ℕ, k + d = l → ∀ x : DyckWordN n,
      qW (2 * n) k * condAvg n (fun y : DyckWordN n => height n y.1 k) (zCent n l) x
        = qW (2 * n) l * zCent n k x := by
  intro d
  induction d with
  | zero =>
    intro k hk x
    have hkl : k = l := by omega
    subst hkl
    rw [condAvg_of_meas _ (zCent_meas k) x]
  | succ d ih =>
    intro k hk x
    have ih' := ih (k + 1) (by omega)
    have hq1 : qW (2 * n) (k + 1) ≠ 0 := (qW_pos (2 * n) (k + 1) (by omega)).ne'
    have hG : condAvg n (fun y : DyckWordN n => height n y.1 (k + 1)) (zCent n l)
        = fun y => (qW (2 * n) l / qW (2 * n) (k + 1)) * zCent n (k + 1) y := by
      funext y
      rw [div_mul_eq_mul_div, eq_div_iff hq1, mul_comm, ih' y]
    rw [← markov k l (by omega) (by omega) (zCent n l) (zCent_meas l) x, hG, condAvg_smul,
      fwd_cent k (by omega) x]
    have hKN : (((2 * n : ℕ) : ℝ) - k) ≠ 0 := by
      have : (k : ℝ) + 3 ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (show k + 3 ≤ 2 * n by omega)
      linarith
    have hfq : qW (2 * n) k * fwdC n k = qW (2 * n) (k + 1) := by
      unfold qW fwdC
      simp only [Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    calc qW (2 * n) k * (qW (2 * n) l / qW (2 * n) (k + 1) * (fwdC n k * zCent n k x))
        = (qW (2 * n) k * fwdC n k) * (qW (2 * n) l / qW (2 * n) (k + 1)) * zCent n k x := by
          ring
      _ = qW (2 * n) l * zCent n k x := by
          rw [hfq]; field_simp

/-! ## The extremal function is nonzero -/

lemma height_one (hn : 1 ≤ n) (x : DyckWordN n) : height n x.1 1 = 1 := by
  have h := height_eq_up x.1 1 (by omega)
  have hu := TwoEnded.upCount_le_self n x.1 1
  have h0 := x.2.1 1 (by omega)
  omega

lemma height_two (hn : 1 ≤ n) (x : DyckWordN n) :
    height n x.1 2 = 0 ∨ height n x.1 2 = 2 := by
  have h := height_eq_up x.1 2 (by omega)
  have hu := TwoEnded.upCount_le_self n x.1 2
  have h0 := x.2.1 2 (by omega)
  omega

lemma zMean_one (hn : 1 ≤ n) : zMean n 1 = 3 := by
  unfold zMean
  simp only [height_one hn, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h := cardD_pos n
  unfold cardD at h ⊢
  norm_num [zf]
  field_simp

lemma zVar_two_pos (hn : 2 ≤ n) : 0 < zVar n 2 := by
  rcases (zVar_nonneg (n := n) 2).lt_or_eq with h | h
  · exact h
  exfalso
  have hall : ∀ x ∈ (univ : Finset (DyckWordN n)), zCent n 2 x ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h.symm
  set x0 : DyckWordN n := ⟨fun i : Fin (2 * n) => decide ((i : ℕ) < n), mountain_isDyck n⟩
  have hx := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (hall x0 (Finset.mem_univ _))
  have hm2 := zMean_fwd (n := n) 1 (by omega)
  rw [zMean_one (by omega)] at hm2
  simp only [zCent, sub_eq_zero] at hx
  have hN : (4 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ 2 * n by omega)
  have hden : ((2 * n : ℕ) : ℝ) - ((1 : ℕ) : ℝ) ≠ 0 := by push_cast at hN ⊢; linarith
  rw [hm2] at hx
  unfold fwdC at hx
  rw [div_mul_eq_mul_div, div_add' _ _ _ hden] at hx
  rcases height_two (by omega) x0 with h2 | h2 <;>
  · rw [h2] at hx
    rw [eq_div_iff hden] at hx
    norm_num [zf] at hx
    push_cast at hx hN
    nlinarith

/-- `ẑ_l ≠ 0` for every interior cut `2 ≤ l ≤ ℓ−2`. -/
theorem zVar_pos (l : ℕ) (hl2 : 2 ≤ l) (hl : l + 2 ≤ 2 * n) : 0 < zVar n l := by
  have hc := zVar_chain (n := n) 2 le_rfl l hl2 hl
  have hp2 := pW_pos (2 * n) 2 le_rfl (by omega)
  have hpl := pW_pos (2 * n) l hl2 hl
  have hv2 := zVar_two_pos (n := n) (by omega)
  have : 0 < pW (2 * n) 2 * zVar n l := by rw [← hc]; positivity
  exact pos_of_mul_pos_right this hp2.le

/-! ## Attainment of the bound -/

/-- **The bound `CorrBound` is attained** by `g = z(H_l) − E z(H_l)`:
`l(l−1)(ℓ−k)(ℓ−k−1) ‖E[g | H_k]‖² = k(k−1)(ℓ−l)(ℓ−l−1) ‖g‖²`. -/
theorem corr_attained (k l : ℕ) (hk2 : 2 ≤ k) (hkl : k ≤ l) (hl : l + 2 ≤ 2 * n) :
    ((l : ℝ) * ((l : ℝ) - 1) * (((2 * n : ℕ) : ℝ) - k) * (((2 * n : ℕ) : ℝ) - k - 1)) *
        ∑ x, condAvg n (fun y : DyckWordN n => height n y.1 k) (zCent n l) x ^ 2
      = ((k : ℝ) * ((k : ℝ) - 1) * (((2 * n : ℕ) : ℝ) - l) * (((2 * n : ℕ) : ℝ) - l - 1)) *
        ∑ x, zCent n l x ^ 2 := by
  set S := ∑ x, condAvg n (fun y : DyckWordN n => height n y.1 k) (zCent n l) x ^ 2 with hSdef
  have hfi := fwd_iter (n := n) l hl (l - k) k (by omega)
  have hS : qW (2 * n) k ^ 2 * S = qW (2 * n) l ^ 2 * zVar n k := by
    rw [hSdef, Finset.mul_sum, zVar, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_pow, hfi x, mul_pow]
  have hch := zVar_chain (n := n) k hk2 l hkl hl
  have hq : qW (2 * n) k ≠ 0 := (qW_pos (2 * n) k (by omega)).ne'
  apply mul_left_cancel₀ hq
  have e : ∑ x, zCent n l x ^ 2 = zVar n l := rfl
  rw [e]
  unfold pW at hch
  unfold qW at hS hq ⊢
  linear_combination ((l : ℝ) * ((l : ℝ) - 1)) * hS
    + ((((2 * n : ℕ) : ℝ) - l) * (((2 * n : ℕ) : ℝ) - l - 1)) * hch

/-- The squared Rayleigh ratios `‖E[g | H_k]‖² / ‖g‖²` over nonzero centred functions `g` of
`H_l` (the ratio is the same for the unnormalised sums and for `L²(π)`, `π` uniform). -/
def corrRatios (n k l : ℕ) : Set ℝ :=
  {r | ∃ g : DyckWordN n → ℝ, Meas (fun y : DyckWordN n => height n y.1 l) g ∧
    ∑ x, g x = 0 ∧ 0 < ∑ x, g x ^ 2 ∧
    r = (∑ x, condAvg n (fun y : DyckWordN n => height n y.1 k) g x ^ 2) / ∑ x, g x ^ 2}

/-- **Paper eq. `eq:allcutcorr`, squared form, EXACT**: for `2 ≤ k ≤ l ≤ ℓ−2` the largest
squared ratio is attained and equals `k(k−1)(ℓ−l)(ℓ−l−1)/(l(l−1)(ℓ−k)(ℓ−k−1))`. -/
theorem corrRatios_isGreatest (k l : ℕ) (hk2 : 2 ≤ k) (hkl : k ≤ l) (hl : l + 2 ≤ 2 * n) :
    IsGreatest (corrRatios n k l) (rho2 (2 * n) k l) := by
  have hD : 0 < (l : ℝ) * ((l : ℝ) - 1) * (((2 * n : ℕ) : ℝ) - k) *
      (((2 * n : ℕ) : ℝ) - k - 1) := by
    have := pW_pos (2 * n) l (by omega) hl
    have h2 := qW_pos (2 * n) k (by omega)
    have hL : (2 : ℝ) ≤ l := by exact_mod_cast (show 2 ≤ l by omega)
    have h1 : 0 < (l : ℝ) * ((l : ℝ) - 1) := by nlinarith
    unfold qW at h2
    have : (l : ℝ) * ((l : ℝ) - 1) * (((2 * n : ℕ) : ℝ) - k) * (((2 * n : ℕ) : ℝ) - k - 1)
        = ((l : ℝ) * ((l : ℝ) - 1)) * ((((2 * n : ℕ) : ℝ) - k) * (((2 * n : ℕ) : ℝ) - k - 1)) := by
      ring
    rw [this]; exact mul_pos h1 h2
  refine ⟨⟨zCent n l, zCent_meas l, sum_zCent l, zVar_pos l (by omega) hl, ?_⟩, ?_⟩
  · have hV := zVar_pos (n := n) l (by omega) hl
    have hA := corr_attained (n := n) k l hk2 hkl hl
    have e : ∑ x, zCent n l x ^ 2 = zVar n l := rfl
    rw [e] at hA ⊢
    unfold rho2
    rw [div_eq_div_iff hD.ne' hV.ne']
    linarith
  · rintro r ⟨g, hg, hg0, hgpos, rfl⟩
    have hb := corrBound n k l hk2 hkl hl g hg hg0
    unfold rho2
    rw [div_le_div_iff₀ hgpos hD]
    linarith

/-- The supremum of the squared ratios equals `ρ_{kl}²`. -/
theorem corrRatios_sSup (k l : ℕ) (hk2 : 2 ≤ k) (hkl : k ≤ l) (hl : l + 2 ≤ 2 * n) :
    sSup (corrRatios n k l) = rho2 (2 * n) k l :=
  (corrRatios_isGreatest k l hk2 hkl hl).csSup_eq

/-! ## The norm `ρ_{kl}` itself, in `L²(D_n, π)` with `π` uniform -/

/-- The `L²(π)` norm, `π` uniform on `D_n`. -/
noncomputable def piNorm (n : ℕ) (g : DyckWordN n → ℝ) : ℝ :=
  Real.sqrt ((∑ x, g x ^ 2) / cardD n)

lemma sumsq_pos_of_ne {g : DyckWordN n → ℝ} (hg : g ≠ 0) : 0 < ∑ x, g x ^ 2 := by
  rcases (Finset.sum_nonneg (fun x (_ : x ∈ (univ : Finset (DyckWordN n))) =>
      sq_nonneg (g x))).lt_or_eq with h | h
  · exact h
  exfalso
  apply hg
  funext x
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (g x))).mp h.symm x
    (Finset.mem_univ _)
  simpa using this

lemma piNorm_ratio (g h : DyckWordN n → ℝ) (hh : 0 < ∑ x, h x ^ 2) :
    piNorm n g / piNorm n h = Real.sqrt ((∑ x, g x ^ 2) / ∑ x, h x ^ 2) := by
  have hC := cardD_pos n
  unfold piNorm
  rw [← Real.sqrt_div' _ (div_nonneg hh.le hC.le)]
  congr 1
  field_simp

/-- The ratios `‖E[g | H_k]‖_π / ‖g‖_π` over nonzero centred functions `g` of `H_l`. -/
def corrNorms (n k l : ℕ) : Set ℝ :=
  {r | ∃ g : DyckWordN n → ℝ, Meas (fun y : DyckWordN n => height n y.1 l) g ∧
    ∑ x, g x = 0 ∧ g ≠ 0 ∧
    r = piNorm n (condAvg n (fun y : DyckWordN n => height n y.1 k) g) / piNorm n g}

/-- **Paper eq. `eq:allcutcorr`, EXACT**: `ρ_{kl}`, the norm of conditional expectation from
centred functions of `H_l` to functions of `H_k`, is attained and equals
`√(k(k−1)(ℓ−l)(ℓ−l−1) / (l(l−1)(ℓ−k)(ℓ−k−1)))`. -/
theorem corrNorms_isGreatest (k l : ℕ) (hk2 : 2 ≤ k) (hkl : k ≤ l) (hl : l + 2 ≤ 2 * n) :
    IsGreatest (corrNorms n k l)
      (Real.sqrt
        (((k : ℝ) * ((k : ℝ) - 1) * (((2 * n : ℕ) : ℝ) - l) * (((2 * n : ℕ) : ℝ) - l - 1)) /
          ((l : ℝ) * ((l : ℝ) - 1) * (((2 * n : ℕ) : ℝ) - k) * (((2 * n : ℕ) : ℝ) - k - 1)))) := by
  have hG := corrRatios_isGreatest (n := n) k l hk2 hkl hl
  obtain ⟨⟨g0, hg0, hg00, hg0pos, hr0⟩, hub⟩ := hG
  refine ⟨⟨g0, hg0, hg00, ?_, ?_⟩, ?_⟩
  · intro h; rw [h] at hg0pos; simp at hg0pos
  · rw [piNorm_ratio _ _ hg0pos, ← hr0]; rfl
  · rintro r ⟨g, hg, hgc, hgne, rfl⟩
    have hpos := sumsq_pos_of_ne hgne
    rw [piNorm_ratio _ _ hpos]
    exact Real.sqrt_le_sqrt (hub ⟨g, hg, hgc, hpos, rfl⟩)

/-- `ρ_{kl} = sup = max`, as in eq. `eq:allcutcorr`. -/
theorem corrNorms_sSup (k l : ℕ) (hk2 : 2 ≤ k) (hkl : k ≤ l) (hl : l + 2 ≤ 2 * n) :
    sSup (corrNorms n k l)
      = Real.sqrt
        (((k : ℝ) * ((k : ℝ) - 1) * (((2 * n : ℕ) : ℝ) - l) * (((2 * n : ℕ) : ℝ) - l - 1)) /
          ((l : ℝ) * ((l : ℝ) - 1) * (((2 * n : ℕ) : ℝ) - k) * (((2 * n : ℕ) : ℝ) - k - 1))) :=
  (corrNorms_isGreatest k l hk2 hkl hl).csSup_eq

/-- **Summary (eq. `eq:allcutcorr` as an equality)**: the upper bound holds for every centred
function of `H_l`, and the nonzero centred function `ẑ_l = z(H_l) − E z(H_l)` attains it. -/
theorem allcutcorr_exact (n : ℕ) :
    CorrBound n ∧
    ∀ k l : ℕ, 2 ≤ k → k ≤ l → l + 2 ≤ 2 * n →
      Meas (fun y : DyckWordN n => height n y.1 l) (zCent n l) ∧
      ∑ x, zCent n l x = 0 ∧ zCent n l ≠ 0 ∧
      ((l : ℝ) * ((l : ℝ) - 1) * (((2 * n : ℕ) : ℝ) - k) * (((2 * n : ℕ) : ℝ) - k - 1)) *
          ∑ x, condAvg n (fun y : DyckWordN n => height n y.1 k) (zCent n l) x ^ 2
        = ((k : ℝ) * ((k : ℝ) - 1) * (((2 * n : ℕ) : ℝ) - l) * (((2 * n : ℕ) : ℝ) - l - 1)) *
          ∑ x, zCent n l x ^ 2 := by
  refine ⟨corrBound n, fun k l hk2 hkl hl => ⟨zCent_meas l, sum_zCent l, ?_,
    corr_attained k l hk2 hkl hl⟩⟩
  intro h
  have hv := zVar_pos (n := n) l (by omega) hl
  unfold zVar at hv
  rw [h] at hv
  simp at hv

end ACF
end DyckCert
