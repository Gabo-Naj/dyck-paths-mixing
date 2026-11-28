/-
The height kernel `K_{i,j} ψ (h) = E[ψ(H_j) | H_i = h]`,
its factorisation into one-step kernels (Markov property), and the one-step kernel
`K_{i,i+1} ψ (h) = p ψ(h+1) + (1-p) ψ(h-1)`.
-/
import Dyckcert.SpectralGap.GapTwelve.Splice
namespace DyckCert
namespace GapTwelve

open Finset

variable {n : ℕ}

/-! ### Locality of heights -/

lemma height_congr_below {c k : ℕ} (hk : k ≤ c) {x y : Fin (2 * n) → Bool}
    (h : ∀ i : Fin (2 * n), (i : ℕ) < c → x i = y i) : height n x k = height n y k := by
  rw [height_eq_sum, height_eq_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : (m : ℕ) < k
  · rw [if_pos hm, if_pos hm, h m (by omega)]
  · rw [if_neg hm, if_neg hm]

lemma height_congr_above {c k : ℕ} (hk : c ≤ k) {x y : Fin (2 * n) → Bool}
    (hc : height n x c = height n y c) (h : ∀ i : Fin (2 * n), c ≤ (i : ℕ) → x i = y i) :
    height n x k = height n y k := by
  have e : spliceW c x y = x := by
    funext i
    simp only [spliceW]
    split_ifs with hi
    · rfl
    · exact (h i (by omega)).symm
  rw [← height_spliceW_ge c k hk x y hc, e]

lemma hgt_dependsBelow {i c : ℕ} (hic : i ≤ c) (φ : ℤ → ℝ) :
    DependsBelow (n := n) c (fun y => φ (hgt n i y)) := by
  intro x y hxy
  simp only [hgt]
  rw [height_congr_below hic hxy]

lemma hgt_dependsAbove {c j : ℕ} (hcj : c ≤ j) (ψ : ℤ → ℝ) :
    DependsAbove (n := n) c (fun y => ψ (hgt n j y)) := by
  intro x y hc hxy
  simp only [hgt] at hc ⊢
  rw [height_congr_above hcj hc hxy]

/-! ### The kernels -/

/-- `Kop n i j ψ h = E[ψ(H_j) | H_i = h]` (and `0` off the support of `H_i`). -/
noncomputable def Kop (n i j : ℕ) (ψ : ℤ → ℝ) (h : ℤ) : ℝ :=
  avgOn n (univ.filter fun x => hgt n i x = h) (fun x => ψ (hgt n j x))

lemma condAvg_hgt (i j : ℕ) (ψ : ℤ → ℝ) (x : DyckWordN n) :
    condAvg n (hgt n i) (fun y => ψ (hgt n j y)) x = Kop n i j ψ (hgt n i x) := rfl

lemma Kop_self (j : ℕ) (ψ : ℤ → ℝ) (x : DyckWordN n) :
    Kop n j j ψ (hgt n j x) = ψ (hgt n j x) :=
  condAvg_of_measurable (hgt n j) (fun y => ψ (hgt n j y)) (fun a b hab => by simp [hab]) x

/-- **Markov factorisation**: `K_{i,j} = K_{i,i+1} K_{i+1,j}` for `i < j`. -/
theorem Kop_comp (i j : ℕ) (hij : i < j) (ψ : ℤ → ℝ) (h : ℤ) :
    Kop n i j ψ h = Kop n i (i + 1) (Kop n (i + 1) j ψ) h := by
  have hcut := markov_cut (i + 1) (fun y : DyckWordN n => if hgt n i y = h then (1 : ℝ) else 0)
    (fun y => ψ (hgt n j y))
    (hgt_dependsBelow (Nat.le_succ i) (fun g => if g = h then (1 : ℝ) else 0))
    (hgt_dependsAbove (by omega) ψ)
  simp only [condAvg_hgt, ite_mul, one_mul, zero_mul] at hcut
  rw [← Finset.sum_filter, ← Finset.sum_filter] at hcut
  unfold Kop avgOn
  rw [hcut]
  rfl

/-- The probability of an up-step after `i` letters, given the height `h` there. -/
noncomputable def pUp (n i : ℕ) (h : ℤ) : ℝ :=
  ((univ.filter fun y : DyckWordN n => hgt n i y = h ∧ hgt n (i + 1) y = h + 1).card : ℝ) /
    ((univ.filter fun y : DyckWordN n => hgt n i y = h).card : ℝ)

lemma hgt_succ (i : ℕ) (hi : i < 2 * n) (y : DyckWordN n) :
    hgt n (i + 1) y = hgt n i y + 1 ∨ hgt n (i + 1) y = hgt n i y - 1 := by
  unfold hgt
  rw [height_succ n y.1 i hi]
  split_ifs
  · left; ring
  · right; ring

/-- **The one-step kernel**. -/
theorem Kop_one_step (i : ℕ) (hi : i < 2 * n) (ψ : ℤ → ℝ) (x : DyckWordN n) :
    Kop n i (i + 1) ψ (hgt n i x)
      = pUp n i (hgt n i x) * ψ (hgt n i x + 1)
        + (1 - pUp n i (hgt n i x)) * ψ (hgt n i x - 1) := by
  set h := hgt n i x with hh
  set C := univ.filter fun y : DyckWordN n => hgt n i y = h with hC
  have hCpos : (0 : ℝ) < (C.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨x, by simp [hC, hh]⟩
  have hpt : ∀ y ∈ C, ψ (hgt n (i + 1) y)
      = if hgt n (i + 1) y = h + 1 then ψ (h + 1) else ψ (h - 1) := by
    intro y hy
    rw [hC, mem_filter] at hy
    rcases hgt_succ i hi y with e | e
    · rw [if_pos (by rw [e, hy.2]), e, hy.2]
    · have hne : hgt n (i + 1) y ≠ h + 1 := by rw [e, hy.2]; omega
      rw [if_neg hne, e, hy.2]
  have hfil : C.filter (fun y => hgt n (i + 1) y = h + 1)
      = univ.filter fun y : DyckWordN n => hgt n i y = h ∧ hgt n (i + 1) y = h + 1 := by
    rw [hC, Finset.filter_filter]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := C) (fun y => hgt n (i + 1) y = h + 1)
  unfold Kop avgOn
  rw [← hC, Finset.sum_congr rfl hpt, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, hfil]
  unfold pUp
  rw [← hC]
  have hneg : ((C.filter fun y => ¬ hgt n (i + 1) y = h + 1).card : ℝ)
      = (C.card : ℝ) - ((univ.filter fun y : DyckWordN n =>
          hgt n i y = h ∧ hgt n (i + 1) y = h + 1).card : ℝ) := by
    rw [← hfil]
    have : ((C.filter fun y => hgt n (i + 1) y = h + 1).card : ℝ)
        + ((C.filter fun y => ¬ hgt n (i + 1) y = h + 1).card : ℝ) = (C.card : ℝ) := by
      exact_mod_cast hsplit
    linarith
  rw [hneg]
  field_simp

end GapTwelve
end DyckCert
