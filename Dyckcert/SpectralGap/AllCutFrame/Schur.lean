/-
The Schur test and the assembly of the all-cut bound
(paper Lemma `lem:allcutframe`, last two paragraphs of the proof), conditional on
the correlation bound `CorrBound` (paper eq. `eq:allcutcorr`, upper bound only).
-/
import Dyckcert.SpectralGap.AllCutFrame.Basic
namespace DyckCert
namespace ACF

open Finset

/-! ## Elementary real facts -/

lemma nat_mul_pred_nonneg (m : ℕ) : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h
    nlinarith

lemma sub_mul_pred_nonneg (N l : ℕ) (hl : l ≤ N) :
    0 ≤ ((N : ℝ) - l) * ((N : ℝ) - l - 1) := by
  have h := nat_mul_pred_nonneg (N - l)
  rw [Nat.cast_sub hl] at h
  exact h

/-- Sum of `l(l-1)` over `l < M`. -/
lemma sum_range_mul_pred (M : ℕ) :
    ∑ l ∈ range M, (l : ℝ) * ((l : ℝ) - 1) = (M : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) - 2) / 3 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Sum of `(N-l)(N-l-1)` over `l < M`. -/
lemma sum_range_rev_mul_pred (N M : ℕ) :
    ∑ l ∈ range M, ((N : ℝ) - l) * ((N : ℝ) - l - 1)
      = ((N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) - 1)
          - ((N : ℝ) - M + 1) * ((N : ℝ) - M) * ((N : ℝ) - M - 1)) / 3 := by
  induction M with
  | zero => simp; ring
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- AM–GM in the square-free form used by the Schur test. -/
lemma two_mul_le_of_sq_le {c p q A B : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (h : c ^ 2 ≤ p * q * A * B) : 2 * c ≤ p * A + q * B := by
  have h1 : 0 ≤ p * A + q * B := add_nonneg (mul_nonneg hp hA) (mul_nonneg hq hB)
  have h2 : (2 * c) ^ 2 ≤ (p * A + q * B) ^ 2 := by nlinarith [sq_nonneg (p * A - q * B)]
  exact abs_le_of_sq_le_sq' h2 h1 |>.2

/-! ## The Schur weights -/

/-- The Schur-test weights: `B(k,l) = ρ_{kl} v_l / v_k`, written without square roots
(`v_k = √(k(k−1)(ℓ−k)(ℓ−k−1))`, `ℓ = N`). -/
noncomputable def Bw (N k l : ℕ) : ℝ :=
  if l < k then ((l : ℝ) * ((l : ℝ) - 1)) / ((k : ℝ) * ((k : ℝ) - 1))
  else (((N : ℝ) - l) * ((N : ℝ) - l - 1)) / (((N : ℝ) - k) * ((N : ℝ) - k - 1))

lemma Bw_nonneg (N k l : ℕ) (hk : k ≤ N) (hl : l ≤ N) : 0 ≤ Bw N k l := by
  unfold Bw
  split_ifs
  · exact div_nonneg (nat_mul_pred_nonneg l) (nat_mul_pred_nonneg k)
  · exact div_nonneg (sub_mul_pred_nonneg N l hl) (sub_mul_pred_nonneg N k hk)

/-- **The Schur row sum** `(Rv)_k / v_k = (ℓ−1)/3`. -/
lemma Bw_row_sum (N k : ℕ) (hk2 : 2 ≤ k) (hkN : k + 2 ≤ N) :
    ∑ l ∈ range (N + 1), Bw N k l = ((N : ℝ) - 1) / 3 := by
  have hkN1 : k ≤ N + 1 := by omega
  rw [← Finset.sum_range_add_sum_Ico _ hkN1]
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hKN : (k : ℝ) + 2 ≤ N := by exact_mod_cast hkN
  have hd1 : (k : ℝ) * ((k : ℝ) - 1) ≠ 0 := by
    have : 0 < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
    exact this.ne'
  have hd2 : ((N : ℝ) - k) * ((N : ℝ) - k - 1) ≠ 0 := by
    have : 0 < ((N : ℝ) - k) * ((N : ℝ) - k - 1) := by nlinarith
    exact this.ne'
  have e1 : ∑ l ∈ range k, Bw N k l
      = (∑ l ∈ range k, (l : ℝ) * ((l : ℝ) - 1)) / ((k : ℝ) * ((k : ℝ) - 1)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l hl => ?_
    have : l < k := Finset.mem_range.mp hl
    simp [Bw, this]
  have e2 : ∑ l ∈ Ico k (N + 1), Bw N k l
      = (∑ l ∈ Ico k (N + 1), ((N : ℝ) - l) * ((N : ℝ) - l - 1))
          / (((N : ℝ) - k) * ((N : ℝ) - k - 1)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l hl => ?_
    have : ¬ l < k := by have := (Finset.mem_Ico.mp hl).1; omega
    simp [Bw, this]
  have e3 : ∑ l ∈ Ico k (N + 1), ((N : ℝ) - l) * ((N : ℝ) - l - 1)
      = ((N : ℝ) - k + 1) * ((N : ℝ) - k) * ((N : ℝ) - k - 1) / 3 := by
    have h := Finset.sum_range_add_sum_Ico
      (fun l : ℕ => ((N : ℝ) - l) * ((N : ℝ) - l - 1)) hkN1
    rw [sum_range_rev_mul_pred, sum_range_rev_mul_pred] at h
    push_cast at h
    linarith
  rw [e1, e2, e3, sum_range_mul_pred]
  have a1 : (k : ℝ) ≠ 0 := by linarith
  have a2 : (k : ℝ) - 1 ≠ 0 := by linarith
  have a3 : (N : ℝ) - k ≠ 0 := by linarith
  have a4 : (N : ℝ) - k - 1 ≠ 0 := by linarith
  field_simp
  ring

/-! ## Deterministic cuts -/

/-- At the cuts `0, 1, ℓ-1, ℓ` the height is the same for every Dyck word. -/
lemma height_det (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ 2 * n) (hk' : k < 2 ∨ 2 * n < k + 2)
    (x : DyckWordN n) : height n x.1 k = if k = 0 ∨ k = 2 * n then 0 else 1 := by
  have h0 := x.2.1
  have hend := x.2.2
  rcases hk' with hk' | hk'
  · interval_cases k
    · simp [height_zero]
    · have hs := height_succ n x.1 0 (by omega)
      rw [height_zero] at hs
      have hnn := h0 1 (by omega)
      have hne : ¬ (1 = 0 ∨ 1 = 2 * n) := by omega
      rw [if_neg hne]
      split_ifs at hs <;> simp at hs <;> omega
  · have hk2 : k = 2 * n - 1 ∨ k = 2 * n := by omega
    rcases hk2 with rfl | rfl
    · have hs := height_succ n x.1 (2 * n - 1) (by omega)
      rw [show 2 * n - 1 + 1 = 2 * n by omega, hend] at hs
      have hnn := h0 (2 * n - 1) (by omega)
      have hne : ¬ (2 * n - 1 = 0 ∨ 2 * n - 1 = 2 * n) := by omega
      rw [if_neg hne]
      split_ifs at hs <;> omega
    · simp [hend]

lemma height_det_eq (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ 2 * n) (hk' : k < 2 ∨ 2 * n < k + 2)
    (x y : DyckWordN n) : height n x.1 k = height n y.1 k := by
  rw [height_det n hn k hk hk' x, height_det n hn k hk hk' y]

/-! ## The correlation bound and the assembly -/

/-- **The correlation bound** (paper eq. `eq:allcutcorr`, upper bound only): for
`2 ≤ k ≤ l ≤ ℓ − 2` and every centred function `g` of `H_l`,
`‖E[g | H_k]‖² ≤ ρ_{kl}² ‖g‖²` with
`ρ_{kl}² = k(k−1)(ℓ−l)(ℓ−l−1) / (l(l−1)(ℓ−k)(ℓ−k−1))`, cleared of denominators. -/
def CorrBound (n : ℕ) : Prop :=
  ∀ k l : ℕ, 2 ≤ k → k ≤ l → l + 2 ≤ 2 * n →
    ∀ g : DyckWordN n → ℝ, Meas (fun y : DyckWordN n => height n y.1 l) g →
      ∑ x, g x = 0 →
      ((l : ℝ) * ((l : ℝ) - 1) * (((2 * n : ℕ) : ℝ) - k) * (((2 * n : ℕ) : ℝ) - k - 1)) *
          ∑ x, condAvg n (fun y : DyckWordN n => height n y.1 k) g x ^ 2
        ≤ ((k : ℝ) * ((k : ℝ) - 1) * (((2 * n : ℕ) : ℝ) - l) * (((2 * n : ℕ) : ℝ) - l - 1)) *
          ∑ x, g x ^ 2

lemma Bw_mul_Bw (N k l : ℕ) (hk2 : 2 ≤ k) (hkl : k ≤ l) (hl : l + 2 ≤ N) :
    Bw N k l * Bw N l k
      = ((k : ℝ) * ((k : ℝ) - 1) * ((N : ℝ) - l) * ((N : ℝ) - l - 1)) /
        ((l : ℝ) * ((l : ℝ) - 1) * ((N : ℝ) - k) * ((N : ℝ) - k - 1)) := by
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hKL : (k : ℝ) ≤ l := by exact_mod_cast hkl
  have hLN : (l : ℝ) + 2 ≤ N := by exact_mod_cast hl
  have a1 : (k : ℝ) ≠ 0 := by linarith
  have a2 : (k : ℝ) - 1 ≠ 0 := by linarith
  have a3 : (N : ℝ) - k ≠ 0 := by linarith
  have a4 : (N : ℝ) - k - 1 ≠ 0 := by linarith
  have b1 : (l : ℝ) ≠ 0 := by linarith
  have b2 : (l : ℝ) - 1 ≠ 0 := by linarith
  have b3 : (N : ℝ) - l ≠ 0 := by linarith
  have b4 : (N : ℝ) - l - 1 ≠ 0 := by linarith
  have hnl : ¬ l < k := by omega
  unfold Bw
  rw [if_neg hnl]
  rcases Nat.lt_or_ge k l with h | h
  · rw [if_pos h]
    field_simp
  · have hkl' : k = l := le_antisymm hkl h
    subst hkl'
    rw [if_neg (lt_irrefl _)]
    field_simp

section Pair

variable (n : ℕ) (f₀ : DyckWordN n → ℝ)

/-- One pair of cuts in the Schur test. -/
lemma pair_le (hcorr : CorrBound n) (hf₀ : ∑ x, f₀ x = 0) (k l : ℕ) (hk2 : 2 ≤ k)
    (hkl : k ≤ l) (hl : l + 2 ≤ 2 * n) :
    2 * ∑ x, condAvg n (fun y : DyckWordN n => height n y.1 k) f₀ x *
        condAvg n (fun y : DyckWordN n => height n y.1 l) f₀ x
      ≤ Bw (2 * n) k l * ∑ x, condAvg n (fun y : DyckWordN n => height n y.1 k) f₀ x ^ 2
        + Bw (2 * n) l k * ∑ x, condAvg n (fun y : DyckWordN n => height n y.1 l) f₀ x ^ 2 := by
  set Pk := condAvg n (fun y : DyckWordN n => height n y.1 k) with hPk
  set gk := Pk f₀ with hgk
  set gl := condAvg n (fun y : DyckWordN n => height n y.1 l) f₀ with hgl
  have hc : ∑ x, gk x * gl x = ∑ x, gk x * Pk gl x := by
    have h := sum_mul_meas (fun y : DyckWordN n => height n y.1 k) gl gk
      (condAvg_meas _ f₀)
    rw [Finset.sum_congr rfl (fun x _ => mul_comm (gk x) (gl x)), h]
    exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ gk (Pk gl)
  have hgl0 : ∑ x, gl x = 0 := by rw [hgl, sum_condAvg']; exact hf₀
  have hcb := hcorr k l hk2 hkl hl gl (condAvg_meas _ f₀) hgl0
  have hprod := Bw_mul_Bw (2 * n) k l hk2 hkl hl
  set D := (l : ℝ) * ((l : ℝ) - 1) * (((2 * n : ℕ) : ℝ) - k) * (((2 * n : ℕ) : ℝ) - k - 1)
  set Nm := (k : ℝ) * ((k : ℝ) - 1) * (((2 * n : ℕ) : ℝ) - l) * (((2 * n : ℕ) : ℝ) - l - 1)
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hKL : (k : ℝ) ≤ l := by exact_mod_cast hkl
  have hLN : (l : ℝ) + 2 ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast hl
  have hD : 0 < D := by
    have h1 : 0 < (l : ℝ) * ((l : ℝ) - 1) := by nlinarith
    have h2 : 0 < (((2 * n : ℕ) : ℝ) - k) * (((2 * n : ℕ) : ℝ) - k - 1) := by nlinarith
    have : D = ((l : ℝ) * ((l : ℝ) - 1)) *
        ((((2 * n : ℕ) : ℝ) - k) * (((2 * n : ℕ) : ℝ) - k - 1)) := by ring
    rw [this]; exact mul_pos h1 h2
  have hX : ∑ x, Pk gl x ^ 2 ≤ Nm / D * ∑ x, gl x ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hD]
    linarith
  have hak : 0 ≤ ∑ x, gk x ^ 2 := Finset.sum_nonneg (fun x _ => sq_nonneg _)
  have hal : 0 ≤ ∑ x, gl x ^ 2 := Finset.sum_nonneg (fun x _ => sq_nonneg _)
  apply two_mul_le_of_sq_le (Bw_nonneg _ _ _ (by omega) (by omega))
    (Bw_nonneg _ _ _ (by omega) (by omega)) hak hal
  rw [hc, hprod]
  calc (∑ x, gk x * Pk gl x) ^ 2 ≤ (∑ x, gk x ^ 2) * ∑ x, Pk gl x ^ 2 := hcs
    _ ≤ (∑ x, gk x ^ 2) * (Nm / D * ∑ x, gl x ^ 2) := mul_le_mul_of_nonneg_left hX hak
    _ = Nm / D * (∑ x, gk x ^ 2) * ∑ x, gl x ^ 2 := by ring

end Pair

/-- **Assembly** (paper, proof of Lemma `lem:allcutframe`, last paragraph): the
correlation bound implies the all-cut variance bound. -/
theorem allCutFrame_of_corr (n : ℕ) (hn : 2 ≤ n) (hcorr : CorrBound n) : AllCutFrame n := by
  intro f
  set N := 2 * n with hN
  set c := avgOn n univ f with hc
  set f₀ : DyckWordN n → ℝ := fun x => f x - c with hf₀def
  have hcard : (0 : ℝ) < (Fintype.card (DyckWordN n) : ℝ) := by
    have : Nonempty (DyckWordN n) := ⟨(mountain_exists' n (by omega)).choose⟩
    exact_mod_cast Fintype.card_pos
  have hf₀ : ∑ x, f₀ x = 0 := by
    simp only [hf₀def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc, avgOn,
      Finset.card_univ]
    field_simp
    ring
  set g : ℕ → DyckWordN n → ℝ :=
    fun k => condAvg n (fun y : DyckWordN n => height n y.1 k) f₀ with hgdef
  set a : ℕ → ℝ := fun k => ∑ x, g k x ^ 2 with hadef
  set F := ∑ x, f₀ x ^ 2 with hFdef
  have ha0 : ∀ k, 0 ≤ a k := fun k => Finset.sum_nonneg (fun x _ => sq_nonneg _)
  have hF0 : 0 ≤ F := Finset.sum_nonneg (fun x _ => sq_nonneg _)
  -- each cut
  have hF2 : ∀ k, ∑ x, (f x - condAvg n (fun y : DyckWordN n => height n y.1 k) f x) ^ 2
      = F - a k := by
    intro k
    have e : ∀ x, f x - condAvg n (fun y : DyckWordN n => height n y.1 k) f x
        = f₀ x - g k x := by
      intro x
      simp only [hgdef, hf₀def, condAvg_sub_const]
      ring
    simp only [e]
    exact pythag _ f₀
  -- deterministic cuts carry nothing
  have hzero : ∀ k, k ≤ N → (k < 2 ∨ N < k + 2) → ∀ x, g k x = 0 := by
    intro k hk hk' x
    simp only [hgdef]
    rw [condAvg_const_key _ (height_det_eq n (by omega) k hk hk') f₀ x, avgOn, hf₀]
    simp
  -- pair bound
  have hpair : ∀ k ∈ range (N + 1), ∀ l ∈ range (N + 1),
      2 * ∑ x, g k x * g l x ≤ Bw N k l * a k + Bw N l k * a l := by
    intro k hk l hl
    have hk' : k ≤ N := by have := Finset.mem_range.mp hk; omega
    have hl' : l ≤ N := by have := Finset.mem_range.mp hl; omega
    have hB1 := Bw_nonneg N k l hk' hl'
    have hB2 := Bw_nonneg N l k hl' hk'
    have hrhs : 0 ≤ Bw N k l * a k + Bw N l k * a l :=
      add_nonneg (mul_nonneg hB1 (ha0 k)) (mul_nonneg hB2 (ha0 l))
    by_cases hkin : 2 ≤ k ∧ k + 2 ≤ N
    · by_cases hlin : 2 ≤ l ∧ l + 2 ≤ N
      · rcases le_total k l with hkl | hlk
        · exact pair_le n f₀ hcorr hf₀ k l hkin.1 hkl hlin.2
        · have h := pair_le n f₀ hcorr hf₀ l k hlin.1 hlk hkin.2
          rw [Finset.sum_congr rfl (fun x _ => mul_comm (g k x) (g l x))]
          linarith
      · have h0 := hzero l hl' (by omega)
        simp [h0, hrhs]
    · have h0 := hzero k hk' (by omega)
      simp [h0, hrhs]
  set S := ∑ k ∈ range (N + 1), a k with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun k _ => ha0 k)
  set G : DyckWordN n → ℝ := fun x => ∑ k ∈ range (N + 1), g k x with hGdef
  -- the Schur test
  have hGS : ∑ x, G x ^ 2 ≤ ((N : ℝ) - 1) / 3 * S := by
    have e1 : ∑ x, G x ^ 2
        = ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1), ∑ x, g k x * g l x := by
      simp only [hGdef, sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
    have e2 : ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1), (Bw N k l * a k + Bw N l k * a l)
        = 2 * ∑ k ∈ range (N + 1), a k * ∑ l ∈ range (N + 1), Bw N k l := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun k l => Bw N l k * a l)]
      simp only [Finset.mul_sum]
      rw [← two_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have e3 : ∀ k ∈ range (N + 1), a k * ∑ l ∈ range (N + 1), Bw N k l
        = ((N : ℝ) - 1) / 3 * a k := by
      intro k hk
      have hk' : k ≤ N := by have := Finset.mem_range.mp hk; omega
      by_cases hkin : 2 ≤ k ∧ k + 2 ≤ N
      · rw [Bw_row_sum N k hkin.1 hkin.2]; ring
      · have h0 := hzero k hk' (by omega)
        have : a k = 0 := by simp [hadef, h0]
        rw [this]; ring
    have h2 : 2 * ∑ x, G x ^ 2
        ≤ ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1), (Bw N k l * a k + Bw N l k * a l) := by
      rw [e1, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l hl => hpair k hk l hl
    rw [e2, Finset.sum_congr rfl e3, ← Finset.mul_sum] at h2
    linarith
  have hSeq : S = ∑ x, f₀ x * G x := by
    simp only [hGdef, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hadef, hgdef]
    rw [sum_mul_condAvg]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hSle : S ≤ ((N : ℝ) - 1) / 3 * F := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ f₀ G
    rw [← hSeq] at hcs
    have hN1 : (0 : ℝ) ≤ ((N : ℝ) - 1) / 3 := by
      have h4 : 4 ≤ N := by omega
      have : (4 : ℝ) ≤ N := by exact_mod_cast h4
      linarith
    have h3 : S ^ 2 ≤ F * (((N : ℝ) - 1) / 3 * S) :=
      hcs.trans (mul_le_mul_of_nonneg_left hGS hF0)
    rcases hS0.lt_or_eq with hpos | hz
    · nlinarith
    · rw [← hz]; exact mul_nonneg hN1 hF0
  -- conclude
  simp only [hF2]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hSdef]
  have hNr : (N : ℝ) = 2 * (n : ℝ) := by rw [hN]; push_cast; ring
  rw [hNr] at hSle
  push_cast
  nlinarith

end ACF
end DyckCert
