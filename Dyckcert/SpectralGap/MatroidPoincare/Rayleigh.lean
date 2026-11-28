/-
An abstract "zero-threshold trickle-down" lemma for a weighted
symmetric nonnegative kernel (the spectral step of the paper's induction:
"`λ ≤ λ²`, contraction, only constants at `1`").

No spectral theorem is used: we maximise the quadratic form on a compact slice
of the hyperplane `∑ w v = 0`, show the maximiser is an eigenvector (Lagrange,
by hand), and conclude with the local inequality and the Dirichlet identity.
-/
import Mathlib

namespace DyckCert
namespace MatroidPoincare

open Finset

section Rayleigh

variable {ι : Type*} [Fintype ι]

/-- The quadratic form `∑ₓ ∑ᵧ M x y v x v y`. -/
noncomputable def qF (M : ι → ι → ℝ) (v : ι → ℝ) : ℝ := ∑ x, ∑ y, M x y * v x * v y

/-- The weighted squared norm `∑ₓ w x v x²`. -/
noncomputable def qG (w : ι → ℝ) (v : ι → ℝ) : ℝ := ∑ x, w x * v x ^ 2

/-- The weighted linear form `∑ₓ w x v x`. -/
noncomputable def lin (w : ι → ℝ) (v : ι → ℝ) : ℝ := ∑ x, w x * v x

lemma aux_lin_zero {a b : ℝ} (h : ∀ t : ℝ, 2 * t * a + t ^ 2 * b ≤ 0) : a = 0 := by
  have hs : 0 < |b| + 1 := by positivity
  set t := a / (|b| + 1) with ht
  have hat : a = t * (|b| + 1) := by rw [ht]; field_simp
  have h1 := h t
  rw [hat] at h1
  have hpos : 0 < 2 * (|b| + 1) + b := by have := neg_abs_le b; linarith
  have h2 : t ^ 2 * (2 * (|b| + 1) + b) ≤ 0 := by nlinarith
  have ht0 : t ^ 2 ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos hc hpos
    linarith
  have : t = 0 := by nlinarith [sq_nonneg t]
  rw [hat, this, zero_mul]

lemma qF_add (M : ι → ι → ℝ) (hsymm : ∀ x y, M x y = M y x) (v u : ι → ℝ) (t : ℝ) :
    qF M (fun x => v x + t * u x)
      = qF M v + 2 * t * (∑ x, u x * ∑ y, M x y * v y) + t ^ 2 * qF M u := by
  have hswap : ∑ x, ∑ y, M x y * v x * u y = ∑ x, ∑ y, M x y * u x * v y := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [hsymm]; ring
  have hpt : ∀ x y, M x y * (v x + t * u x) * (v y + t * u y)
      = M x y * v x * v y + t * (M x y * u x * v y) + t * (M x y * v x * u y)
        + t ^ 2 * (M x y * u x * u y) := by
    intros; ring
  have hA : ∑ x, u x * ∑ y, M x y * v y = ∑ x, ∑ y, M x y * u x * v y := by
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    ring
  simp only [qF, hpt, sum_add_distrib, ← mul_sum]
  rw [hswap, hA]
  ring

lemma qG_add (w : ι → ℝ) (v u : ι → ℝ) (t : ℝ) :
    qG w (fun x => v x + t * u x)
      = qG w v + 2 * t * (∑ x, w x * v x * u x) + t ^ 2 * qG w u := by
  have hpt : ∀ x, w x * (v x + t * u x) ^ 2
      = w x * v x ^ 2 + 2 * t * (w x * v x * u x) + t ^ 2 * (w x * u x ^ 2) := by
    intros; ring
  simp only [qG, hpt, sum_add_distrib, ← mul_sum]

lemma lin_add (w : ι → ℝ) (v u : ι → ℝ) (t : ℝ) :
    lin w (fun x => v x + t * u x) = lin w v + t * lin w u := by
  simp only [lin, mul_add, sum_add_distrib, mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  ring

lemma qF_smul (M : ι → ι → ℝ) (s : ℝ) (u : ι → ℝ) :
    qF M (fun x => s * u x) = s ^ 2 * qF M u := by
  simp only [qF, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

lemma qG_smul (w : ι → ℝ) (s : ℝ) (u : ι → ℝ) :
    qG w (fun x => s * u x) = s ^ 2 * qG w u := by
  simp only [qG, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  ring

lemma lin_smul (w : ι → ℝ) (s : ℝ) (u : ι → ℝ) :
    lin w (fun x => s * u x) = s * lin w u := by
  simp only [lin, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  ring

/-- The Dirichlet identity `c‖v‖² − F(v) = ½ ∑ M (v x − v y)²`. -/
lemma dirichlet_id (w : ι → ℝ) (M : ι → ι → ℝ) (c : ℝ) (hsymm : ∀ x y, M x y = M y x)
    (hrow : ∀ x, ∑ y, M x y = c * w x) (v : ι → ℝ) :
    2 * (c * qG w v - qF M v) = ∑ x, ∑ y, M x y * (v x - v y) ^ 2 := by
  have h1 : ∑ x, ∑ y, M x y * v x ^ 2 = c * qG w v := by
    simp only [qG, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul, hrow]; ring
  have h2 : ∑ x, ∑ y, M x y * v y ^ 2 = c * qG w v := by
    rw [sum_comm, ← h1]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [hsymm]
  have hpt : ∀ x y, M x y * (v x - v y) ^ 2
      = M x y * v x ^ 2 + M x y * v y ^ 2 - 2 * (M x y * v x * v y) := by
    intros; ring
  simp only [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [h1, h2, qF]
  ring

lemma qG_nonneg {w : ι → ℝ} (hw : ∀ x, 1 ≤ w x) (u : ι → ℝ) : 0 ≤ qG w u :=
  sum_nonneg fun x _ => mul_nonneg (by linarith [hw x]) (sq_nonneg _)

lemma eq_zero_of_qG_eq_zero {w : ι → ℝ} (hw : ∀ x, 1 ≤ w x) {u : ι → ℝ}
    (h : qG w u = 0) (x : ι) : u x = 0 := by
  have hall := (sum_eq_zero_iff_of_nonneg (fun y _ => mul_nonneg (by linarith [hw y])
    (sq_nonneg (u y)))).mp h x (mem_univ x)
  have hwx : w x ≠ 0 := by linarith [hw x]
  have := (mul_eq_zero.mp hall).resolve_left hwx
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this

/-- On the compact slice, `F ≤ m G` on the whole hyperplane, where `m` is the max. -/
lemma le_max_mul_qG {w : ι → ℝ} (hw : ∀ x, 1 ≤ w x) (M : ι → ι → ℝ) {m : ℝ}
    (hmax : ∀ u, lin w u = 0 → qG w u ≤ 1 → qF M u ≤ m)
    (u : ι → ℝ) (hu : lin w u = 0) : qF M u ≤ m * qG w u := by
  by_cases hG0 : qG w u = 0
  · have hu0 : u = 0 := funext fun x => eq_zero_of_qG_eq_zero hw hG0 x
    subst hu0
    simp [qF, qG]
  · have hGpos : 0 < qG w u := lt_of_le_of_ne (qG_nonneg hw u) (Ne.symm hG0)
    set s := 1 / Real.sqrt (qG w u) with hs
    have hs2 : s ^ 2 = 1 / qG w u := by
      rw [hs, div_pow, Real.sq_sqrt hGpos.le, one_pow]
    have h1 := hmax (fun x => s * u x) (by rw [lin_smul, hu, mul_zero])
      (by rw [qG_smul, hs2, one_div, inv_mul_cancel₀ hG0])
    rw [qF_smul, hs2] at h1
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hGpos] at h1
    linarith

/-- **Zero-threshold trickle-down, abstract form.**  Let `M` be a symmetric
nonnegative kernel with row sums `c · w` (weights `w ≥ 1`), connected
with diameter `≤ 2`, and satisfying the local inequality `c F(v) ≤ ∑ (Mv)²/w`
(this is `P ≤ P²` for the averaging operator `P`).  Then `F ≤ 0` on the
hyperplane `∑ w v = 0`. -/
theorem rayleigh_nonpos (w : ι → ℝ) (M : ι → ι → ℝ) (c : ℝ)
    (hw : ∀ x, 1 ≤ w x) (hsymm : ∀ x y, M x y = M y x) (hnn : ∀ x y, 0 ≤ M x y)
    (hrow : ∀ x, ∑ y, M x y = c * w x)
    (hconn : ∀ x y, x = y ∨ 0 < M x y ∨ ∃ z, 0 < M x z ∧ 0 < M z y)
    (hloc : ∀ v : ι → ℝ, c * qF M v ≤ ∑ x, (∑ y, M x y * v y) ^ 2 / w x)
    (v : ι → ℝ) (hv : lin w v = 0) : qF M v ≤ 0 := by
  set S : Set (ι → ℝ) := {u | lin w u = 0 ∧ qG w u ≤ 1} with hS
  have hbox : S ⊆ Set.univ.pi (fun _ => Set.Icc (-1 : ℝ) 1) := by
    intro u hu x _
    have h1 : w x * u x ^ 2 ≤ qG w u :=
      single_le_sum (f := fun y => w y * u y ^ 2)
        (fun y _ => mul_nonneg (by linarith [hw y]) (sq_nonneg (u y))) (mem_univ x)
    have h2 : u x ^ 2 ≤ 1 := by nlinarith [hw x, sq_nonneg (u x), hu.2]
    rw [Set.mem_Icc]
    constructor <;> nlinarith [sq_nonneg (u x - 1), sq_nonneg (u x + 1)]
  have hcont_lin : Continuous (lin w) := by unfold lin; fun_prop
  have hcont_G : Continuous (qG w) := by unfold qG; fun_prop
  have hcont_F : Continuous (qF M) := by unfold qF; fun_prop
  have hclosed : IsClosed S :=
    (isClosed_eq hcont_lin continuous_const).inter (isClosed_le hcont_G continuous_const)
  have hcpt : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hbox
  have h0 : (0 : ι → ℝ) ∈ S := by
    refine ⟨?_, ?_⟩ <;> simp [lin, qG]
  obtain ⟨v₀, hv₀, hmax⟩ := hcpt.exists_isMaxOn ⟨0, h0⟩ hcont_F.continuousOn
  have hmax' : ∀ u, lin w u = 0 → qG w u ≤ 1 → qF M u ≤ qF M v₀ :=
    fun u h1 h2 => isMaxOn_iff.mp hmax u ⟨h1, h2⟩
  set m := qF M v₀ with hm_def
  by_cases hm : m ≤ 0
  · set t := 1 / (1 + qG w v) with ht
    have hG := qG_nonneg hw v
    have htpos : 0 < t := by positivity
    have hmem := hmax' (fun x => t * v x) (by rw [lin_smul, hv, mul_zero]) (by
      rw [qG_smul, ht, div_pow, one_pow, div_mul_eq_mul_div, one_mul,
        div_le_one (by positivity)]
      nlinarith)
    rw [qF_smul] at hmem
    by_contra hcon
    push Not at hcon
    have := mul_pos (pow_pos htpos 2) hcon
    linarith
  exfalso
  push Not at hm
  -- step a: `F ≤ m G` on the hyperplane
  have hA : ∀ u, lin w u = 0 → qF M u ≤ m * qG w u :=
    le_max_mul_qG hw M (fun u h1 h2 => hmax' u h1 h2)
  -- step b: the maximiser is normalised
  have hG1 : qG w v₀ = 1 := by
    have h1 := hA v₀ hv₀.1
    have h2 := hv₀.2
    have : 1 ≤ qG w v₀ := by
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_left hc hm
      linarith
    linarith
  -- step c: Lagrange condition
  set z : ι → ℝ := fun x => ∑ y, M x y * v₀ y - m * w x * v₀ x with hz
  have hlag : ∀ u, lin w u = 0 → ∑ x, u x * z x = 0 := by
    intro u hu
    have hsplit : ∑ x, u x * z x
        = ∑ x, u x * ∑ y, M x y * v₀ y - m * ∑ x, w x * v₀ x * u x := by
      simp only [hz, mul_sub, sum_sub_distrib, mul_sum (s := univ) (a := m)]
      congr 1
      refine sum_congr rfl fun x _ => ?_
      ring
    have key : ∀ t : ℝ, 2 * t * (∑ x, u x * z x) + t ^ 2 * (qF M u - m * qG w u) ≤ 0 := by
      intro t
      have hlin : lin w (fun x => v₀ x + t * u x) = 0 := by
        rw [lin_add, hv₀.1, hu, mul_zero, add_zero]
      have h1 := hA _ hlin
      rw [qF_add M hsymm, qG_add, hG1] at h1
      rw [hsplit]
      nlinarith
    exact aux_lin_zero key
  -- step d: the maximiser is an eigenvector
  have hne : Nonempty ι := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have : qG w v₀ = 0 := by simp [qG, univ_eq_empty]
    linarith
  have hMv : ∑ x, ∑ y, M x y * v₀ y = c * lin w v₀ := by
    rw [sum_comm]
    simp only [lin, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_mul, show ∑ x, M x y = c * w y from by
      rw [← hrow y]; exact sum_congr rfl fun x _ => hsymm x y]
    ring
  have hsumz : ∑ x, z x = 0 := by
    have : ∑ x, m * w x * v₀ x = m * lin w v₀ := by
      rw [lin, mul_sum]; exact sum_congr rfl fun x _ => by ring
    simp only [hz, sum_sub_distrib]
    rw [hMv, this, hv₀.1]
    ring
  set W := ∑ x, w x with hW_def
  have hW : 0 < W := sum_pos (fun x _ => by linarith [hw x]) univ_nonempty
  have hz0 : ∀ x, z x = 0 := by
    set k := lin w z / W with hk
    have hlu : lin w (fun x => z x - k) = 0 := by
      have : lin w (fun x => z x - k) = lin w z - k * W := by
        simp only [lin, mul_sub, sum_sub_distrib, hW_def]
        congr 1
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by ring
      rw [this, hk, div_mul_cancel₀ _ hW.ne']
      ring
    have h1 := hlag _ hlu
    have h2 : ∑ x, (z x - k) * z x = ∑ x, z x ^ 2 - k * ∑ x, z x := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [h2, hsumz, mul_zero, sub_zero] at h1
    intro x
    have := (sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (z y))).mp h1 x (mem_univ x)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have heig : ∀ x, ∑ y, M x y * v₀ y = m * w x * v₀ x := fun x => by
    have := hz0 x
    simp only [hz] at this
    linarith
  -- step e: the local inequality gives `c m ≤ m²`
  have hcm : c ≤ m := by
    have h1 := hloc v₀
    have h2 : ∑ x, (∑ y, M x y * v₀ y) ^ 2 / w x = m ^ 2 * qG w v₀ := by
      rw [qG, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [heig x]
      have : w x ≠ 0 := by linarith [hw x]
      field_simp
    rw [h2, hG1, ← hm_def] at h1
    nlinarith
  -- step f: Dirichlet identity forces `v₀` constant on edges
  have hD := dirichlet_id w M c hsymm hrow v₀
  rw [hG1, ← hm_def] at hD
  have hDnn : ∀ x ∈ univ, 0 ≤ ∑ y, M x y * (v₀ x - v₀ y) ^ 2 :=
    fun x _ => sum_nonneg fun y _ => mul_nonneg (hnn x y) (sq_nonneg _)
  have hD0 : ∑ x, ∑ y, M x y * (v₀ x - v₀ y) ^ 2 = 0 := by
    have := sum_nonneg hDnn
    linarith
  have hedge : ∀ x y, 0 < M x y → v₀ x = v₀ y := by
    intro x y hxy
    have h1 := (sum_eq_zero_iff_of_nonneg hDnn).mp hD0 x (mem_univ x)
    have h2 := (sum_eq_zero_iff_of_nonneg (fun y _ => mul_nonneg (hnn x y)
      (sq_nonneg (v₀ x - v₀ y)))).mp h1 y (mem_univ y)
    have h3 := (mul_eq_zero.mp h2).resolve_left hxy.ne'
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3
    linarith
  -- step g: connectivity makes `v₀` constant, hence zero
  have hconst : ∀ x y, v₀ x = v₀ y := by
    intro x y
    rcases hconn x y with h | h | ⟨z', h1, h2⟩
    · rw [h]
    · exact hedge x y h
    · rw [hedge x z' h1, hedge z' y h2]
  obtain ⟨x₀⟩ := hne
  have hlin0 : lin w v₀ = v₀ x₀ * W := by
    rw [lin, hW_def, mul_sum]
    exact sum_congr rfl fun x _ => by rw [hconst x x₀]; ring
  rw [hv₀.1] at hlin0
  have hx₀ : v₀ x₀ = 0 := by
    rcases mul_eq_zero.mp hlin0.symm with h | h
    · exact h
    · exact absurd h hW.ne'
  have : qG w v₀ = 0 := by
    simp only [qG]
    exact sum_eq_zero fun x _ => by rw [hconst x x₀, hx₀]; ring
  linarith

end Rayleigh

end MatroidPoincare
end DyckCert
