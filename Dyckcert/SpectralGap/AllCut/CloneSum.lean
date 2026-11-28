/-
The averaging over orientations in the
proof of Lemma `allcutclone`.

A core `T` with one vacancy, at `2c − 4`, in the block before the last one
has a deficit `(1/3)·contr`; its partner `τ T` (the clone swap of that block,
which keeps `c`) has the vacancy at `2c − 5` and a credit `(2/3)·contr` for the
*same* contrast.  `partner` is an involution of the cores, so the deficits sum
to at most half of the credits (`sum_delta_nonneg`).
-/
import Dyckcert.SpectralGap.AllCut.Clone
namespace DyckCert
namespace AllCut

open Finset MatroidPoincare Cliques Marginals

variable {n : ℕ}

/-- The partner core: the clone swap of the block `{2c−5, 2c−4}` (identity if
`c < 3`). -/
def partner (T : Finset (Fin (2 * n))) : Finset (Fin (2 * n)) :=
  if h : 3 ≤ (clique n T).card ∧ (clique n T).card ≤ n then
    T.image (clonePos n ⟨(clique n T).card - 3, by omega⟩)
  else T

lemma partner_of (T : Finset (Fin (2 * n))) (j : Fin n)
    (hj : (j : ℕ) + 3 = (clique n T).card) (hcn : (clique n T).card ≤ n) :
    partner T = T.image (clonePos n j) := by
  unfold partner
  rw [dif_pos ⟨by omega, hcn⟩]
  have hjj : (⟨(clique n T).card - 3, by omega⟩ : Fin n) = j :=
    Fin.ext (show (clique n T).card - 3 = (j : ℕ) by omega)
  rw [hjj]

lemma partner_of_not (T : Finset (Fin (2 * n)))
    (h : ¬ (3 ≤ (clique n T).card ∧ (clique n T).card ≤ n)) : partner T = T := dif_neg h

lemma card_clique_partner (T : Finset (Fin (2 * n))) :
    (clique n (partner T)).card = (clique n T).card := by
  unfold partner
  split_ifs
  · exact card_clique_image_clonePos _ _
  · rfl

lemma partner_partner (T : Finset (Fin (2 * n))) : partner (partner T) = T := by
  by_cases h : 3 ≤ (clique n T).card ∧ (clique n T).card ≤ n
  · have hj : (⟨(clique n T).card - 3, by omega⟩ : Fin n).val + 3 = (clique n T).card := by
      simp only; omega
    rw [partner_of (partner T) ⟨(clique n T).card - 3, by omega⟩
        (by rw [card_clique_partner]; exact hj) (by rw [card_clique_partner]; exact h.2),
      partner_of T _ hj h.2, image_clonePos_image]
  · rw [partner_of_not (partner T) (by rwa [card_clique_partner]), partner_of_not T h]

lemma partner_mem_cores {T : Finset (Fin (2 * n))} (hT : T ∈ cores n) :
    partner T ∈ cores n := by
  unfold partner
  split_ifs
  · simp only [cores, mem_powersetCard, subset_univ, true_and] at hT ⊢
    rw [card_image_clonePos]; exact hT
  · exact hT

/-- **The partner pays the deficit**: the deficit of `T` (vacancy at `2c − 4`,
occupied `2c − 5`) equals the credit of `partner T` (vacancy at `2c − 5`). -/
theorem bad_eq_good_partner {T : Finset (Fin (2 * n))} (hT : T.card = n - 1) (hn : 1 ≤ n)
    {f : DyckWordN n → ℝ} (hf : CloneInvariant n f) :
    (if Bpred T then bad f T else 0)
      = (if Apred (partner T) then good f (partner T) else 0) := by
  have hcp := card_clique_partner T
  rcases lt_or_ge (clique n T).card 3 with hc | hc
  · have hB : ¬ Bpred T := fun h => by have := h.1; omega
    have hA : ¬ Apred (partner T) := fun h => by have := h.1; omega
    rw [if_neg hB, if_neg hA]
  have hc2 : 2 ≤ (clique n T).card := by omega
  obtain ⟨hK1, hK0, hP, hD, hcn⟩ := tail_facts hT hn hc2
  set c := (clique n T).card with hcdef
  set j : Fin n := ⟨c - 3, by omega⟩ with hjdef
  have hjv : (j : ℕ) = c - 3 := rfl
  have hj : 2 * (j : ℕ) + 2 < 2 * n := by omega
  have hpart : partner T = T.image (clonePos n j) := partner_of T j (by omega) hcn
  rw [hpart] at hcp ⊢
  set T' := T.image (clonePos n j) with hT'def
  have hT' : T'.card = n - 1 := by rw [hT'def, card_image_clonePos, hT]
  set p5 : Fin (2 * n) := ⟨2 * j + 1, by omega⟩ with hp5def
  set p4 : Fin (2 * n) := ⟨2 * j + 2, hj⟩ with hp4def
  have hp5v : (p5 : ℕ) + 5 = 2 * c := by simp only [hp5def]; omega
  have hp4v : (p4 : ℕ) + 4 = 2 * c := by simp only [hp4def]; omega
  have hcl5 : clonePos n j p5 = p4 := clonePos_left j hj
  have hcl4 : clonePos n j p4 = p5 := clonePos_right j hj
  have hmemT' : ∀ i, i ∈ T' ↔ clonePos n j i ∈ T := mem_image_clonePos j T
  have hiff : Apred T' ↔ Bpred T := by
    unfold Apred Bpred
    rw [hcp]
    constructor
    · rintro ⟨h3, i, hi, hiv⟩
      have hi4 : i = p4 := Fin.ext (by omega)
      rw [hi4, hmemT', hcl4] at hi
      exact ⟨h3, p5, hi, hp5v⟩
    · rintro ⟨h3, i, hi, hiv⟩
      have hi5 : i = p5 := Fin.ext (by omega)
      refine ⟨h3, p4, ?_, hp4v⟩
      rw [hmemT', hcl4, ← hi5]; exact hi
  by_cases hB : Bpred T
  swap
  · rw [if_neg hB, if_neg (fun h => hB (hiff.mp h))]
  rw [if_pos hB, if_pos (hiff.mpr hB)]
  obtain ⟨i5, hi5, hi5v⟩ := hB.2
  have hp5T : p5 ∈ T := by
    have : i5 = p5 := Fin.ext (by omega)
    rwa [this] at hi5
  have eqk : ∀ y ∈ clique n T, ∀ z ∈ clique n T, addPos n T y = addPos n T z → y = z :=
    fun y hy z hz h => addPos_injOn hT hn (mem_coe.mpr hy) (mem_coe.mpr hz) h
  have eqk' : ∀ y ∈ clique n T', ∀ z ∈ clique n T', addPos n T' y = addPos n T' z → y = z :=
    fun y hy z hz h => addPos_injOn hT' hn (mem_coe.mpr hy) (mem_coe.mpr hz) h
  by_cases h4 : p4 ∈ T
  · have hbad : bad f T = 0 :=
      sum_ite_key_zero (fun a => a + 4 = 2 * c) _ fun x hx h =>
        addPos_notMem hT hn hx h4 (by omega)
    have hp5T' : p5 ∈ T' := by rw [hmemT', hcl5]; exact h4
    have hgood : good f T' = 0 := by
      unfold good
      rw [hcp]
      exact sum_ite_key_zero (fun a => a + 5 = 2 * c) _ fun x hx h =>
        addPos_notMem hT' hn hx hp5T' (by omega)
    rw [hbad, hgood]
  obtain ⟨x₄, hx₄, hk₄⟩ := hP p4 h4 (by omega)
  obtain ⟨-, x₂, hx₂, hk₂, hC4, -, -⟩ := tail_contrasts hT hn hc2 hf
  have hbad : bad f T = 2 / 3 * (f x₄ - f x₂) ^ 2 := by
    rw [← hC4 x₄ hx₄ (by omega)]
    exact sum_ite_key (fun a => a + 4 = 2 * c) _ hx₄
      (fun x hx h => eqk x hx x₄ hx₄ (by omega)) (show addPos n T x₄ + 4 = 2 * c by omega)
  have hc2' : 2 ≤ (clique n T').card := by omega
  obtain ⟨-, x₂', hx₂', hk₂', -, hC5', -⟩ := tail_contrasts hT' hn hc2' hf
  rw [hcp] at hk₂' hC5'
  obtain ⟨hm4, hk4'⟩ := key_cloneMap hT hn j hx₄
  have hx4fin : (⟨addPos n T x₄, addPos_lt hT hn hx₄⟩ : Fin (2 * n)) = p4 := Fin.ext hk₄
  rw [hx4fin, hcl4] at hk4'
  have hp4T' : p4 ∈ T' := by rw [hmemT', hcl4]; exact hp5T
  have hno4 : ∀ y ∈ clique n T', addPos n T' y + 4 ≠ 2 * c :=
    fun y hy h => addPos_notMem hT' hn hy hp4T' (by omega)
  have hgood : good f T' = 2 / 3 * (f (cloneMap n j x₄) - f x₂') ^ 2 := by
    rw [← hC5' _ hm4 (by rw [hk4']; omega) hno4]
    unfold good
    rw [hcp]
    exact sum_ite_key (fun a => a + 5 = 2 * c) _ hm4
      (fun x hx h => eqk' x hx _ hm4 (by rw [hk4']; omega))
      (show addPos n T' (cloneMap n j x₄) + 5 = 2 * c by rw [hk4']; omega)
  obtain ⟨hm2, hk2'⟩ := key_cloneMap hT hn j hx₂
  have hx2fix : clonePos n j ⟨addPos n T x₂, addPos_lt hT hn hx₂⟩
      = ⟨addPos n T x₂, addPos_lt hT hn hx₂⟩ :=
    clonePos_of_ne j hj _ (by simp only; omega) (by simp only; omega)
  rw [hx2fix] at hk2'
  have hk2'' : addPos n T' (cloneMap n j x₂) = addPos n T x₂ := hk2'
  have he2 : cloneMap n j x₂ = x₂' := eqk' _ hm2 x₂' hx₂' (by omega)
  rw [hbad, hgood, hf, ← he2, hf]

/-- **Averaging over orientations**: the deficits are paid by the partners. -/
theorem sum_bad_eq_sum_good {f : DyckWordN n → ℝ} (hn : 1 ≤ n) (hf : CloneInvariant n f) :
    ∑ T ∈ cores n, (if Bpred T then bad f T else 0)
      = ∑ T ∈ cores n, (if Apred T then good f T else 0) := by
  have hcard : ∀ T ∈ cores n, T.card = n - 1 := fun T hT => by
    simpa [cores, mem_powersetCard] using hT
  rw [Finset.sum_congr rfl fun T hT => bad_eq_good_partner (hcard T hT) hn hf]
  exact Finset.sum_nbij' partner partner (fun T hT => partner_mem_cores hT)
    (fun T hT => partner_mem_cores hT) (fun T _ => partner_partner T)
    (fun T _ => partner_partner T) (fun T _ => rfl)

/-- **`∑_T Δ_T ≥ 0`** on the clone-invariant sector. -/
theorem sum_delta_nonneg {f : DyckWordN n → ℝ} (hn : 1 ≤ n) (hf : CloneInvariant n f) :
    0 ≤ ∑ T ∈ cores n, Delta f T := by
  have hcard : ∀ T ∈ cores n, T.card = n - 1 := fun T hT => by
    simpa [cores, mem_powersetCard] using hT
  have h1 : ∀ T ∈ cores n,
      2 / 3 * (if Apred T then good f T else 0) - 1 / 3 * (if Bpred T then bad f T else 0)
        ≤ Delta f T := fun T hT =>
    (phi_ge_psi (hcard T hT) hn hf).trans (delta_ge (hcard T hT) hn hf)
  refine le_trans ?_ (Finset.sum_le_sum h1)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_bad_eq_sum_good hn hf]
  have : 0 ≤ ∑ T ∈ cores n, (if Apred T then good f T else 0) :=
    Finset.sum_nonneg fun T _ => by
      split_ifs
      · exact good_nonneg f T
      · exact le_rfl
  linarith

/-! ## Lemma `allcutclone` -/

/-- **Eq. `allcutcontrasts`**, summed over the cores:
`2⟨f,Lf⟩ − ⟨f,A^- f⟩ − (10/3)⟨f, D_- f⟩ = ∑_T Δ_T`. -/
theorem eminus_identity (hn : 1 ≤ n) (f : DyckWordN n → ℝ) :
    2 * dirich n f - Aminus n f - 10 / 3 * Dminus n f = ∑ T ∈ cores n, Delta f T := by
  have hcard : ∀ T ∈ cores n, T.card = n - 1 := fun T hT => by
    simpa [cores, mem_powersetCard] using hT
  have hV : ∀ T ∈ cores n, varSum (clique n T) f
      = ∑ x ∈ clique n T, contr (clique n T) (addPos n T) f x :=
    fun T hT => varSum_eq_sum_contr _ _ _ (addPos_injOn (hcard T hT) hn)
  have hA : ∀ T ∈ cores n, ∑ k ∈ range (2 * n + 1), varSum (fibK n T k) f
      = ∑ x ∈ clique n T, ((addPos n T x : ℝ) + 1) * contr (clique n T) (addPos n T) f x :=
    fun T hT => sum_cuts_varSum _ _ _ (addPos_injOn (hcard T hT) hn) (2 * n)
      (fun x hx => (addPos_lt (hcard T hT) hn hx).le)
  rw [dirich_eq_sum_cliques hn]
  unfold Aminus Dminus
  rw [Finset.sum_comm (s := range (2 * n + 1)), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [hA T hT, hV T hT]
  unfold Delta
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- **Lemma `allcutclone`**, deletion half: on the clone-invariant sector,
`⟨f, E^- f⟩ ≥ (10/3)⟨f, D_- f⟩`. -/
theorem cloneRemainder (hn : 1 ≤ n) : CloneRemainder n := by
  intro f hf
  have h := eminus_identity hn f
  have h2 := sum_delta_nonneg hn hf
  linarith

end AllCut
end DyckCert
