/-
Paper §`sec:mixing`, assembled: the real-valued warm start by truncation, the
continuous-time mixing bound (`eq:cont`), and the statement
`LazyContinuousComparison` of the lazy/continuous comparison of §`sec:disc`
(Levin–Peres–Wilmer, *Markov Chains and Mixing Times*, 2nd ed., Theorem 20.3),
which is proved as `lazyContinuousComparison` in `Dyckcert/Core.lean`.
-/
import Dyckcert.UpperBound.SectionTwelve
namespace DyckCert
namespace SectionTwelveAssembly

open Finset
open NormedSpace
open SectionTwelve

/-! ## §1  The warm start by truncation, over `ℝ` (paper §`sec:mixing`)

`DyckCert.warm_start_truncation` (`Dyckcert/UpperBound/UpperInternal.lean`) is stated for
rational probability vectors, but `contDist n μ t` is genuinely real valued
(it carries `Real.exp`).  The argument is scalar-agnostic; only the
conditioning step `cond_off_measure` mentions `ℚ`, so it is the only thing
that has to be redone.  The convexity toolkit (`phi_nonneg`,
`truncation_mass_le`, `second_moment_le`) is already real valued and is reused
verbatim. -/

/-- **Conditioning off a small set**, real-valued version of
`DyckCert.cond_off_measure`.  If `μ(E) = p ≤ 1/32` then `ν = μ(· | Eᶜ)` is a
real probability vector with `tvR n μ ν ≤ 1/32`. -/
lemma cond_off_measureR (n : ℕ) (μ : DyckWordN n → ℝ) (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ1 : ∑ x, μ x = 1) (E : Finset (DyckWordN n)) (p : ℝ)
    (hp : p = ∑ x ∈ E, μ x) (hple : p ≤ 1 / 32) :
    (∀ x, 0 ≤ (if x ∈ E then (0 : ℝ) else μ x / (1 - p))) ∧
      (∑ x, (if x ∈ E then (0 : ℝ) else μ x / (1 - p))) = 1 ∧
      tvR n μ (fun x => if x ∈ E then (0 : ℝ) else μ x / (1 - p)) ≤ 1 / 32 := by
  classical
  have hp0 : (0 : ℝ) ≤ p := by rw [hp]; exact Finset.sum_nonneg fun x _ => hμ0 x
  have hq : (0 : ℝ) < 1 - p := by linarith
  have hE1 : (univ : Finset (DyckWordN n)).filter (fun x => x ∈ E) = E := by
    ext x; simp
  have hE2 : (univ : Finset (DyckWordN n)).filter (fun x => x ∉ E) = univ \ E := by
    ext x; simp
  have hcompl : ∑ x ∈ univ \ E, μ x = 1 - p := by
    have hs := Finset.sum_sdiff (f := μ) (Finset.subset_univ E)
    rw [hp]
    linarith [hs, hμ1]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    by_cases h : x ∈ E
    · simp [h]
    · simp only [h, if_false]
      exact div_nonneg (hμ0 x) hq.le
  · rw [Finset.sum_ite, hE1, hE2, Finset.sum_const_zero, zero_add, ← Finset.sum_div,
      hcompl, div_self hq.ne']
  · have habs : ∀ x : DyckWordN n,
        |μ x - (if x ∈ E then (0 : ℝ) else μ x / (1 - p))|
          = if x ∈ E then μ x else μ x * (p / (1 - p)) := by
      intro x
      by_cases h : x ∈ E
      · simp only [h, if_true, sub_zero]
        exact abs_of_nonneg (hμ0 x)
      · simp only [h, if_false]
        have e : μ x - μ x / (1 - p) = -(μ x * (p / (1 - p))) := by
          field_simp
          ring
        rw [e, abs_neg]
        exact abs_of_nonneg (mul_nonneg (hμ0 x) (div_nonneg hp0 hq.le))
    have e2 : (1 - p) * (p / (1 - p)) = p := by field_simp
    simp only [tvR]
    rw [Finset.sum_congr rfl (fun x (_ : x ∈ (univ : Finset (DyckWordN n))) => habs x),
      Finset.sum_ite, hE1, hE2, ← Finset.sum_mul, hcompl, ← hp, e2]
    linarith

/-- **Warm start by truncation over `ℝ`** (paper §`sec:mixing`), the real-valued
counterpart of `DyckCert.warm_start_truncation`: a real probability vector `μ`
whose density `f = μ·M` relative to the uniform law has entropy at most
`A log(en)` can be conditioned to a real probability vector `ν` with
`tvR n μ ν ≤ 1/32` and `∑ₓ (ν x · M)²/M ≤ (en)^C`.

As in the rational version, the conclusion bounds the second moment
`E_π[g²]` (`g = dν/dπ`) rather than `χ² = E_π[g²] − 1`; the two differ by the
additive constant `1`, immaterial since `C` is existentially quantified. -/
theorem warm_start_truncationR (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ μ : DyckWordN n → ℝ,
      (∀ x, 0 ≤ μ x) → (∑ x, μ x) = 1 →
      ent n (fun x => μ x * (Fintype.card (DyckWordN n) : ℝ)) ≤
        A * Real.log (Real.exp 1 * n) →
      ∃ ν : DyckWordN n → ℝ, (∀ x, 0 ≤ ν x) ∧ (∑ x, ν x) = 1 ∧
        tvR n μ ν ≤ 1 / 32 ∧
        (∑ x, (ν x * (Fintype.card (DyckWordN n) : ℝ)) ^ 2 /
          (Fintype.card (DyckWordN n) : ℝ)) ≤ (Real.exp 1 * (n : ℝ)) ^ C := by
  classical
  refine ⟨32 * A + 2, by linarith, ?_⟩
  intro n hn μ hμ0 hμ1 hent
  have hne : Nonempty (DyckWordN n) := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    haveI := hc
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hμ1
    exact absurd hμ1 (by norm_num)
  have hMn : 0 < Fintype.card (DyckWordN n) := Fintype.card_pos_iff.mpr hne
  have hM : (0 : ℝ) < (Fintype.card (DyckWordN n) : ℝ) := by exact_mod_cast hMn
  have hnR : (0 : ℝ) < (n : ℝ) := by
    have h : 0 < n := by omega
    exact_mod_cast h
  have hL1 : 1 ≤ Real.log (Real.exp 1 * (n : ℝ)) := one_le_log_en n hn
  set L : ℝ := Real.log (Real.exp 1 * (n : ℝ)) with hLdef
  set f : DyckWordN n → ℝ :=
    fun x => μ x * (Fintype.card (DyckWordN n) : ℝ) with hfdef
  have hf0 : ∀ x, 0 ≤ f x := fun x => mul_nonneg (hμ0 x) hM.le
  have hfsum : ∑ x, f x = (Fintype.card (DyckWordN n) : ℝ) := by
    simp only [hfdef]
    rw [← Finset.sum_mul, hμ1, one_mul]
  have havg : avgOn n univ f = 1 := by
    rw [avgOn, Finset.card_univ, hfsum, div_self hM.ne']
  have hentE : ent n f
      = (∑ x, f x * Real.log (f x)) / (Fintype.card (DyckWordN n) : ℝ) := by
    unfold ent entOn
    rw [havg, Real.log_one, mul_zero, sub_zero, avgOn, Finset.card_univ]
  rw [hentE, div_le_iff₀ hM] at hent
  set K : ℝ := Real.exp (1 + 32 * A * L) with hKdef
  have hKpos : (0 : ℝ) < K := Real.exp_pos _
  have hKlog : Real.log K = 1 + 32 * A * L := by rw [hKdef, Real.log_exp]
  have hmass := truncation_mass_le n f hf0 hfsum K (32 * A * L) hKpos hKlog.ge
  have hAL : (0 : ℝ) < A * L := mul_pos hA (by linarith)
  have hSle : ∑ x ∈ univ.filter (fun x => K < f x), f x
      ≤ (Fintype.card (DyckWordN n) : ℝ) / 32 := by
    have e : (A * L) * (32 * (∑ x ∈ univ.filter (fun x => K < f x), f x))
        = 32 * A * L * (∑ x ∈ univ.filter (fun x => K < f x), f x) := by ring
    have h1 : (A * L) * (32 * (∑ x ∈ univ.filter (fun x => K < f x), f x))
        ≤ (A * L) * (Fintype.card (DyckWordN n) : ℝ) := by
      rw [e]; linarith [hmass, hent]
    have h2 := le_of_mul_le_mul_left h1 hAL
    linarith
  set p : ℝ := ∑ x ∈ univ.filter (fun x => K < f x), μ x with hpdef
  have hpR : p = (∑ x ∈ univ.filter (fun x => K < f x), f x)
      / (Fintype.card (DyckWordN n) : ℝ) := by
    rw [hpdef]
    simp only [hfdef]
    rw [← Finset.sum_mul, mul_div_assoc, div_self hM.ne', mul_one]
  have hpleR : p ≤ 1 / 32 := by
    rw [hpR, div_le_iff₀ hM]
    linarith [hSle]
  have hqR : (0 : ℝ) < 1 - p := by linarith
  obtain ⟨hν0, hνsum, hνtv⟩ :=
    cond_off_measureR n μ hμ0 hμ1 (univ.filter (fun x => K < f x)) p hpdef hpleR
  obtain ⟨ν, hνdef⟩ : ∃ ν : DyckWordN n → ℝ, ν =
      fun x => if x ∈ univ.filter (fun x => K < f x) then (0 : ℝ)
        else μ x / (1 - p) := ⟨_, rfl⟩
  have hν0' : ∀ x, 0 ≤ ν x := by simp only [hνdef]; exact hν0
  have hνsum' : ∑ x, ν x = 1 := by simp only [hνdef]; exact hνsum
  have hνtv' : tvR n μ ν ≤ 1 / 32 := by rw [hνdef]; exact hνtv
  refine ⟨ν, hν0', hνsum', hνtv', ?_⟩
  have hg0 : ∀ x : DyckWordN n, 0 ≤ ν x * (Fintype.card (DyckWordN n) : ℝ) :=
    fun x => mul_nonneg (hν0' x) hM.le
  have hgB : ∀ x : DyckWordN n,
      ν x * (Fintype.card (DyckWordN n) : ℝ) ≤ K / (1 - p) := by
    intro x
    by_cases h : K < f x
    · have hx : ν x = 0 := by
        simp only [hνdef]
        rw [if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)]
      rw [hx, zero_mul]
      exact le_of_lt (div_pos hKpos hqR)
    · have hx : ν x = μ x / (1 - p) := by
        simp only [hνdef]
        rw [if_neg (show x ∉ (univ : Finset (DyckWordN n)).filter (fun y => K < f y)
          from fun hc => h (Finset.mem_filter.mp hc).2)]
      have hfx : f x ≤ K := not_lt.mp h
      rw [hx]
      have e : (μ x / (1 - p)) * (Fintype.card (DyckWordN n) : ℝ)
          = f x / (1 - p) := by
        simp only [hfdef]
        rw [div_mul_eq_mul_div]
      rw [e]
      exact div_le_div_right_aux hqR hfx
  have hgsum : ∑ x, ν x * (Fintype.card (DyckWordN n) : ℝ)
      = (Fintype.card (DyckWordN n) : ℝ) := by
    rw [← Finset.sum_mul, hνsum', one_mul]
  refine (second_moment_le n (fun x => ν x * (Fintype.card (DyckWordN n) : ℝ))
    (K / (1 - p)) hg0 hgB hgsum hMn).trans ?_
  have h31 : (31 : ℝ) / 32 ≤ 1 - p := by linarith
  have hstep1 : K / (1 - p) ≤ 32 * K / 31 := by
    rw [div_le_iff₀ hqR]
    nlinarith [hKpos, h31, mul_le_mul_of_nonneg_left h31 hKpos.le]
  have hen : (0 : ℝ) < Real.exp 1 * (n : ℝ) := mul_pos (Real.exp_pos 1) hnR
  have hlog3231 : Real.log (32 / 31) ≤ 1 / 31 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 32 / 31 by norm_num)
    linarith
  have hKe : 32 * K / 31 = Real.exp (Real.log (32 / 31) + (1 + 32 * A * L)) := by
    rw [Real.exp_add, Real.exp_log (show (0 : ℝ) < 32 / 31 by norm_num), hKdef]
    ring
  have hrpow : (Real.exp 1 * (n : ℝ)) ^ (32 * A + 2)
      = Real.exp (L * (32 * A + 2)) := by
    rw [Real.rpow_def_of_pos hen, ← hLdef]
  rw [hrpow]
  refine hstep1.trans ?_
  rw [hKe]
  refine Real.exp_le_exp.mpr ?_
  have e3 : L * (32 * A + 2) = 32 * A * L + 2 * L := by ring
  rw [e3]
  linarith [hL1, hlog3231]

/-! ## §2  Semigroup law, linearity, and the total-variation toolkit -/

/-- `S_0 = id`. -/
lemma contDist_zero (n : ℕ) (μ : DyckWordN n → ℝ) : contDist n μ 0 = μ := by
  unfold contDist
  rw [zero_smul, exp_zero]
  rfl

/-- **The semigroup law** `S_s S_t = S_{s+t}`. -/
lemma contDist_add (n : ℕ) (μ : DyckWordN n → ℝ) (s t : ℝ) :
    contDist n (contDist n μ s) t = contDist n μ (s + t) := by
  unfold contDist
  have hc : Commute (t • Gen n) (s • Gen n) :=
    ((Commute.refl (Gen n)).smul_left t).smul_right s
  rw [show s + t = t + s from add_comm s t, add_smul,
    exp_add_of_commute_of_mem_ball hc (mem_expSeries_eball _) (mem_expSeries_eball _)]
  rfl

/-- The semigroup is linear in the initial law. -/
lemma contDist_sub (n : ℕ) (μ ν : DyckWordN n → ℝ) (t : ℝ) (y : DyckWordN n) :
    contDist n (fun x => μ x - ν x) t y = contDist n μ t y - contDist n ν t y := by
  unfold contDist
  have he : (fun x => μ x - ν x) = μ - ν := rfl
  rw [he, map_sub]
  rfl

/-- Affine combinations pass through the semigroup. -/
lemma contDist_smul_add (n : ℕ) (a b : ℝ) (μ ν : DyckWordN n → ℝ) (t : ℝ)
    (y : DyckWordN n) :
    contDist n (fun x => a * μ x + b * ν x) t y
      = a * contDist n μ t y + b * contDist n ν t y := by
  unfold contDist
  have he : (fun x => a * μ x + b * ν x) = a • μ + b • ν := by
    funext x
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [he, map_add, map_smul, map_smul]
  simp

lemma tvR_nonneg (n : ℕ) (μ ν : DyckWordN n → ℝ) : 0 ≤ tvR n μ ν :=
  div_nonneg (Finset.sum_nonneg fun x _ => abs_nonneg _) (by norm_num)

lemma tvR_triangle (n : ℕ) (μ ν ρ : DyckWordN n → ℝ) :
    tvR n μ ρ ≤ tvR n μ ν + tvR n ν ρ := by
  have h : ∑ x, |μ x - ρ x| ≤ (∑ x, |μ x - ν x|) + ∑ x, |ν x - ρ x| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => abs_sub_le (μ x) (ν x) (ρ x)
  unfold tvR
  linarith

/-- **Total variation is nonincreasing along the continuous-time semigroup.**
Proof: split `μ − ν` into its positive and negative parts, which the semigroup
maps to nonnegative vectors of the same total mass. -/
theorem tvR_contDist_le (n : ℕ) (hn : 1 ≤ n) (μ ν : DyckWordN n → ℝ) {t : ℝ}
    (ht : 0 ≤ t) : tvR n (contDist n μ t) (contDist n ν t) ≤ tvR n μ ν := by
  classical
  obtain ⟨vp, hvpdef⟩ : ∃ vp : DyckWordN n → ℝ, vp = fun x => max (μ x - ν x) 0 :=
    ⟨_, rfl⟩
  obtain ⟨vm, hvmdef⟩ : ∃ vm : DyckWordN n → ℝ, vm = fun x => max (ν x - μ x) 0 :=
    ⟨_, rfl⟩
  have hvp0 : ∀ x, 0 ≤ vp x := by intro x; rw [hvpdef]; exact le_max_right _ _
  have hvm0 : ∀ x, 0 ≤ vm x := by intro x; rw [hvmdef]; exact le_max_right _ _
  have hμν : (fun x => μ x - ν x) = fun x => vp x - vm x := by
    funext x
    simp only [hvpdef, hvmdef]
    rcases le_or_gt 0 (μ x - ν x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h.le, max_eq_left (by linarith)]; ring
  have habs : ∀ x, |μ x - ν x| = vp x + vm x := by
    intro x
    simp only [hvpdef, hvmdef]
    rcases le_or_gt 0 (μ x - ν x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_right h.le, max_eq_left (by linarith), abs_of_neg h]; ring
  have hkey : ∀ y, |contDist n μ t y - contDist n ν t y|
      ≤ contDist n vp t y + contDist n vm t y := by
    intro y
    have h1 : contDist n μ t y - contDist n ν t y
        = contDist n vp t y - contDist n vm t y := by
      rw [← contDist_sub n μ ν t y, ← contDist_sub n vp vm t y, hμν]
    have ha := contDist_nonneg n vp hvp0 ht y
    have hb := contDist_nonneg n vm hvm0 ht y
    rw [h1, abs_sub_le_iff]
    constructor <;> linarith
  have hsum : ∑ y, |contDist n μ t y - contDist n ν t y| ≤ ∑ x, |μ x - ν x| := by
    calc ∑ y, |contDist n μ t y - contDist n ν t y|
        ≤ ∑ y, (contDist n vp t y + contDist n vm t y) :=
          Finset.sum_le_sum fun y _ => hkey y
      _ = (∑ y, contDist n vp t y) + ∑ y, contDist n vm t y := Finset.sum_add_distrib
      _ = (∑ y, vp y) + ∑ y, vm y := by
          rw [contDist_mass n hn vp t, contDist_mass n hn vm t]
      _ = ∑ x, |μ x - ν x| := by
          rw [← Finset.sum_add_distrib]
          exact (Finset.sum_congr rfl fun x _ => habs x).symm
  unfold tvR
  linarith

/-- Distance to the uniform law is nonincreasing in time. -/
lemma tvR_contDist_pi_le (n : ℕ) (hn : 1 ≤ n) (μ : DyckWordN n → ℝ) {s t : ℝ}
    (ht : 0 ≤ t) :
    tvR n (contDist n μ (s + t)) (piR n) ≤ tvR n (contDist n μ s) (piR n) := by
  have h1 := tvR_contDist_le n hn (contDist n μ s) (piR n) ht
  rw [contDist_add n μ s t, contDist_piR n hn t] at h1
  exact h1

/-! ## §3  The spectral finish from a warm start -/

lemma log_256_le_six : Real.log 256 ≤ 6 := by
  have h : (256 : ℝ) = 2 ^ (8 : ℕ) := by norm_num
  have h2 := Real.log_two_lt_d9
  rw [h, Real.log_pow]
  push_cast
  linarith

/-- **From a warm start to `1/32` in total variation.**  If `ν` is a
probability vector with `χ²`-type second moment at most `B`, then running the
continuous-time chain for a time `T` with
`2T/(45(2n−1)) ≥ log B + log 256` brings it within `1/32` of the uniform law. -/
theorem tvR_le_of_warm (n : ℕ) (hn : 1 ≤ n)
    (hgap : ∀ f : DyckWordN n → ℝ, ∑ x, f x = 0 →
      (n : ℝ) / 45 * ∑ x, f x ^ 2 ≤
        ∑ x, ∑ y, if (x ≠ y ∧ ∃ i j, i < j ∧ step n x i j = y) then
          (f x - f y) ^ 2 / 2 else 0)
    (ν : DyckWordN n → ℝ) (hsum : ∑ x, ν x = 1) (B : ℝ) (hB : 0 < B)
    (hchi : (∑ y, (ν y * (Fintype.card (DyckWordN n) : ℝ) - 1) ^ 2)
        / (Fintype.card (DyckWordN n) : ℝ) ≤ B)
    {T : ℝ} (hT : 0 ≤ T)
    (hTbig : Real.log B + Real.log 256 ≤ 2 / (45 * (2 * (n : ℝ) - 1)) * T) :
    tvR n (contDist n ν T) (piR n) ≤ 1 / 32 := by
  have hM := card_pos_real n
  have h := tvR_sq_le_of_gap n hn hgap ν hsum hT
  have hdens : ∀ y : DyckWordN n,
      contDens n ν 0 y = ν y * (Fintype.card (DyckWordN n) : ℝ) := by
    intro y
    rw [contDens, contDist_zero]
  have hDeq : (∑ y, (contDens n ν 0 y - 1) ^ 2)
      = ∑ y, (ν y * (Fintype.card (DyckWordN n) : ℝ) - 1) ^ 2 :=
    Finset.sum_congr rfl fun y _ => by rw [hdens y]
  have hD : (∑ y, (contDens n ν 0 y - 1) ^ 2)
      / (Fintype.card (DyckWordN n) : ℝ) ≤ B := by
    rw [hDeq]; exact hchi
  have hexp : Real.exp (-(2 / (45 * (2 * (n : ℝ) - 1)) * T))
      * ((∑ y, (contDens n ν 0 y - 1) ^ 2) / (Fintype.card (DyckWordN n) : ℝ))
      ≤ 1 / 256 := by
    have h1 : Real.exp (-(2 / (45 * (2 * (n : ℝ) - 1)) * T))
        * ((∑ y, (contDens n ν 0 y - 1) ^ 2) / (Fintype.card (DyckWordN n) : ℝ))
        ≤ Real.exp (-(2 / (45 * (2 * (n : ℝ) - 1)) * T)) * B :=
      mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le
    have h2 : Real.exp (-(2 / (45 * (2 * (n : ℝ) - 1)) * T)) * B
        = Real.exp (Real.log B + -(2 / (45 * (2 * (n : ℝ) - 1)) * T)) := by
      rw [Real.exp_add, Real.exp_log hB]; ring
    have h3 : Real.exp (Real.log B + -(2 / (45 * (2 * (n : ℝ) - 1)) * T))
        ≤ Real.exp (-Real.log 256) := Real.exp_le_exp.mpr (by linarith)
    have h4 : Real.exp (-Real.log 256) = 1 / 256 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 256)]
      norm_num
    rw [h2] at h1
    rw [h4] at h3
    linarith
  have htv0 := tvR_nonneg n (contDist n ν T) (piR n)
  nlinarith [h, hexp, htv0]

/-! ## §4  The continuous-time mixing bound (paper eq. `eq:cont`) -/

/-- **Continuous-time mixing from a strictly positive start** (paper
eq. `eq:cont`).  Given the defective MLSI and the spectral-gap bound, from any
strictly positive initial law the continuous-time chain is within `1/16` of the
uniform law after time `C·n·log(en)`, and stays there.

The strict positivity hypothesis is what `ent_le_after_time` needs (via
`contDist_pos`).  It is removed for point masses in `contMixing_delta_of`
below, by linearity of the semigroup rather than by an irreducibility
argument. -/
theorem contMixing_pos_of (C₁ : ℝ) (hC₁ : 0 < C₁)
    (hmlsi : ∀ n : ℕ, 2 ≤ n → ∀ f : DyckWordN n → ℝ, (∀ x, 0 < f x) →
      avgOn n univ f = 1 →
      (n : ℝ) / 32 * ent n f - C₁ * n * Real.log (Real.exp 1 * n) ≤ diss n f)
    (hgap : ∀ n : ℕ, 2 ≤ n → ∀ f : DyckWordN n → ℝ, ∑ x, f x = 0 →
      (n : ℝ) / 45 * ∑ x, f x ^ 2 ≤
        ∑ x, ∑ y, if (x ≠ y ∧ ∃ i j, i < j ∧ step n x i j = y) then
          (f x - f y) ^ 2 / 2 else 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ μ : DyckWordN n → ℝ,
      (∀ x, 0 < μ x) → (∑ x, μ x) = 1 →
      ∀ T : ℝ, C * (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) ≤ T →
        tvR n (contDist n μ T) (piR n) ≤ 1 / 16 := by
  obtain ⟨C₂, hC₂, hwarm⟩ := warm_start_truncationR (32 * C₁ + 1) (by linarith)
  refine ⟨64 + 45 * (C₂ + 6), by linarith, ?_⟩
  intro n hn μ hμ hsum T hT
  have hn1 : (1 : ℕ) ≤ n := by omega
  have hM := card_pos_real n
  have hMne : (Fintype.card (DyckWordN n) : ℝ) ≠ 0 := ne_of_gt hM
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL1 : 1 ≤ Real.log (Real.exp 1 * (n : ℝ)) := one_le_log_en n hn
  have hLpos : (0 : ℝ) < Real.log (Real.exp 1 * (n : ℝ)) := by linarith
  have h2n : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have h2n' : (2 * (n : ℝ) - 1) ≠ 0 := ne_of_gt h2n
  -- Phase 1: entropy decay to `O(log(en))`
  obtain ⟨T₁, hT₁0, hT₁le, hT₁ent⟩ :=
    ent_le_after_time n hn C₁ hC₁ (hmlsi n hn) μ hμ hsum
  have hμ₁0 : ∀ x, 0 ≤ contDist n μ T₁ x :=
    fun x => contDist_nonneg n μ (fun y => (hμ y).le) hT₁0 x
  have hμ₁sum : ∑ x, contDist n μ T₁ x = 1 := by
    rw [contDist_mass n hn1 μ T₁, hsum]
  -- Phase 2: the warm start of paper §`sec:mixing`, over `ℝ`
  obtain ⟨ν, hν0, hνsum, hνtv, hνchi⟩ :=
    hwarm n hn (contDist n μ T₁) hμ₁0 hμ₁sum hT₁ent
  have hnu1 : ∑ y, ν y * (Fintype.card (DyckWordN n) : ℝ)
      = (Fintype.card (DyckWordN n) : ℝ) := by
    rw [← Finset.sum_mul, hνsum, one_mul]
  have hconst : ∑ _y : DyckWordN n, (1 : ℝ) = (Fintype.card (DyckWordN n) : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hsplit : (∑ y, (ν y * (Fintype.card (DyckWordN n) : ℝ) - 1) ^ 2)
      = (∑ y, (ν y * (Fintype.card (DyckWordN n) : ℝ)) ^ 2)
        - 2 * (Fintype.card (DyckWordN n) : ℝ)
        + (Fintype.card (DyckWordN n) : ℝ) := by
    have e : ∀ y : DyckWordN n, (ν y * (Fintype.card (DyckWordN n) : ℝ) - 1) ^ 2
        = (ν y * (Fintype.card (DyckWordN n) : ℝ)) ^ 2
          - 2 * (ν y * (Fintype.card (DyckWordN n) : ℝ)) + 1 := fun y => by ring
    rw [Finset.sum_congr rfl (fun y _ => e y), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hnu1, hconst]
  have hchi' : (∑ y, (ν y * (Fintype.card (DyckWordN n) : ℝ) - 1) ^ 2)
      / (Fintype.card (DyckWordN n) : ℝ) ≤ (Real.exp 1 * (n : ℝ)) ^ C₂ := by
    have hd : (∑ y, (ν y * (Fintype.card (DyckWordN n) : ℝ)) ^ 2)
        / (Fintype.card (DyckWordN n) : ℝ)
        = ∑ y, (ν y * (Fintype.card (DyckWordN n) : ℝ)) ^ 2
            / (Fintype.card (DyckWordN n) : ℝ) := by rw [Finset.sum_div]
    have he : ((∑ y, (ν y * (Fintype.card (DyckWordN n) : ℝ)) ^ 2)
          - 2 * (Fintype.card (DyckWordN n) : ℝ)
          + (Fintype.card (DyckWordN n) : ℝ)) / (Fintype.card (DyckWordN n) : ℝ)
        = (∑ y, (ν y * (Fintype.card (DyckWordN n) : ℝ)) ^ 2)
            / (Fintype.card (DyckWordN n) : ℝ) - 1 := by
      have e0 : (∑ y, (ν y * (Fintype.card (DyckWordN n) : ℝ)) ^ 2)
            - 2 * (Fintype.card (DyckWordN n) : ℝ)
            + (Fintype.card (DyckWordN n) : ℝ)
          = (∑ y, (ν y * (Fintype.card (DyckWordN n) : ℝ)) ^ 2)
            - (Fintype.card (DyckWordN n) : ℝ) := by ring
      rw [e0, sub_div, div_self hMne]
    rw [hsplit, he, hd]
    linarith [hνchi]
  -- Phase 3: the spectral finish
  have hB : (0 : ℝ) < (Real.exp 1 * (n : ℝ)) ^ C₂ :=
    Real.rpow_pos_of_pos (by positivity) _
  have hlogB : Real.log ((Real.exp 1 * (n : ℝ)) ^ C₂)
      = C₂ * Real.log (Real.exp 1 * (n : ℝ)) := Real.log_rpow (by positivity) _
  obtain ⟨T₂, hT₂def⟩ : ∃ T₂ : ℝ, T₂ =
      45 * (2 * (n : ℝ) - 1) * ((C₂ + 6) * Real.log (Real.exp 1 * (n : ℝ))) / 2 :=
    ⟨_, rfl⟩
  have hT₂0 : 0 ≤ T₂ := by
    rw [hT₂def]
    have h1 : (0 : ℝ) ≤ 45 * (2 * (n : ℝ) - 1) := by linarith
    have h2 : (0 : ℝ) ≤ (C₂ + 6) * Real.log (Real.exp 1 * (n : ℝ)) :=
      (mul_pos (by linarith : (0 : ℝ) < C₂ + 6) hLpos).le
    exact div_nonneg (mul_nonneg h1 h2) (by norm_num)
  have hrate : 2 / (45 * (2 * (n : ℝ) - 1)) * T₂
      = (C₂ + 6) * Real.log (Real.exp 1 * (n : ℝ)) := by
    rw [hT₂def]
    field_simp
  have hTbig : Real.log ((Real.exp 1 * (n : ℝ)) ^ C₂) + Real.log 256
      ≤ 2 / (45 * (2 * (n : ℝ) - 1)) * T₂ := by
    rw [hlogB, hrate]
    nlinarith [log_256_le_six, hL1]
  have hfin := tvR_le_of_warm n hn1 (hgap n hn) ν hνsum
    ((Real.exp 1 * (n : ℝ)) ^ C₂) hB hchi' hT₂0 hTbig
  -- Combine: `S_{T₂}` is a total-variation contraction
  have hcomb : tvR n (contDist n μ (T₁ + T₂)) (piR n) ≤ 1 / 16 := by
    have h1 : contDist n μ (T₁ + T₂) = contDist n (contDist n μ T₁) T₂ :=
      (contDist_add n μ T₁ T₂).symm
    have h2 := tvR_triangle n (contDist n (contDist n μ T₁) T₂)
      (contDist n ν T₂) (piR n)
    have h3 := tvR_contDist_le n hn1 (contDist n μ T₁) ν hT₂0
    rw [h1]
    linarith
  -- Extend to every later time
  have hT₂le : T₂ ≤ 45 * (C₂ + 6) * (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) := by
    rw [hT₂def]
    have hprod : (0 : ℝ) < 45 * (C₂ + 6) * Real.log (Real.exp 1 * (n : ℝ)) :=
      mul_pos (by linarith : (0 : ℝ) < 45 * (C₂ + 6)) hLpos
    nlinarith [hprod]
  have hle : T₁ + T₂ ≤ T := by nlinarith [hT₁le, hT₂le, hT]
  have hmono := tvR_contDist_pi_le n hn1 μ (s := T₁ + T₂) (t := T - (T₁ + T₂))
    (by linarith)
  rw [show T₁ + T₂ + (T - (T₁ + T₂)) = T by ring] at hmono
  linarith

/-! ## §5  The point-mass start

`ent_le_after_time` needs `∀ x, 0 < μ x`.  From a point mass, strict positivity
of `f_t` for `t > 0` follows from connectivity of the legal-transposition graph
(paper §`sec:mixing`); that route, as in the paper, is formalized in
`Dyckcert/UpperBound/PointMass.lean` (`PointMass.adj_connected`,
`PointMass.contDist_pos_of_prob`).

The point-mass conclusion here does not use connectivity.  It is obtained from
the strictly positive smoothed law `μ = ½δ_{x₀} + ½π`: the semigroup is linear
and fixes `π`, so `μ S_T − π = ½(δ_{x₀} S_T − π)` exactly.  The cost is a
factor `2` in the final bound (`1/8` instead of `1/16`). -/

/-- The point mass at `x₀`, as a real vector. -/
noncomputable def deltaR (n : ℕ) (x₀ : DyckWordN n) : DyckWordN n → ℝ :=
  fun x => ((delta n x₀ x : ℚ) : ℝ)

lemma deltaR_apply (n : ℕ) (x₀ x : DyckWordN n) :
    deltaR n x₀ x = if x = x₀ then (1 : ℝ) else 0 := by
  unfold deltaR delta
  by_cases h : x = x₀ <;> simp [h]

lemma deltaR_nonneg (n : ℕ) (x₀ x : DyckWordN n) : 0 ≤ deltaR n x₀ x := by
  rw [deltaR_apply]
  split <;> norm_num

lemma deltaR_sum (n : ℕ) (x₀ : DyckWordN n) : ∑ x, deltaR n x₀ x = 1 := by
  rw [Finset.sum_congr rfl (fun x _ => deltaR_apply n x₀ x)]
  simp

lemma piR_pos (n : ℕ) (x : DyckWordN n) : 0 < piR n x := by
  rw [piR_apply]
  exact inv_pos.mpr (card_pos_real n)

lemma piR_sum (n : ℕ) : ∑ x, piR n x = 1 := by
  rw [Finset.sum_congr rfl (fun x _ => piR_apply n x), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt (card_pos_real n))]

/-- **Continuous-time mixing from a point mass** (paper eq. `eq:cont`).
Obtained from `contMixing_pos_of` applied to `½δ_{x₀} + ½π`, using only
linearity of the semigroup and `contDist_piR`; no irreducibility of the
legal-transposition graph is used, and the bound is `1/8`. -/
theorem contMixing_delta_of (C₁ : ℝ) (hC₁ : 0 < C₁)
    (hmlsi : ∀ n : ℕ, 2 ≤ n → ∀ f : DyckWordN n → ℝ, (∀ x, 0 < f x) →
      avgOn n univ f = 1 →
      (n : ℝ) / 32 * ent n f - C₁ * n * Real.log (Real.exp 1 * n) ≤ diss n f)
    (hgap : ∀ n : ℕ, 2 ≤ n → ∀ f : DyckWordN n → ℝ, ∑ x, f x = 0 →
      (n : ℝ) / 45 * ∑ x, f x ^ 2 ≤
        ∑ x, ∑ y, if (x ≠ y ∧ ∃ i j, i < j ∧ step n x i j = y) then
          (f x - f y) ^ 2 / 2 else 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ x₀ : DyckWordN n,
      ∀ T : ℝ, C * (n : ℝ) * Real.log (Real.exp 1 * (n : ℝ)) ≤ T →
        tvR n (contDist n (deltaR n x₀) T) (piR n) ≤ 1 / 8 := by
  obtain ⟨C, hC, hmix⟩ := contMixing_pos_of C₁ hC₁ hmlsi hgap
  refine ⟨C, hC, ?_⟩
  intro n hn x₀ T hT
  have hn1 : (1 : ℕ) ≤ n := by omega
  obtain ⟨μ, hμdef⟩ : ∃ μ : DyckWordN n → ℝ,
      μ = fun x => (1 / 2) * deltaR n x₀ x + (1 / 2) * piR n x := ⟨_, rfl⟩
  have hμpos : ∀ x, 0 < μ x := by
    intro x
    simp only [hμdef]
    have h1 := deltaR_nonneg n x₀ x
    have h2 := piR_pos n x
    linarith
  have hμsum : ∑ x, μ x = 1 := by
    simp only [hμdef]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, deltaR_sum,
      piR_sum]
    norm_num
  have hmix' := hmix n hn μ hμpos hμsum T hT
  have hlin : ∀ y, contDist n μ T y
      = (1 / 2) * contDist n (deltaR n x₀) T y + (1 / 2) * contDist n (piR n) T y := by
    intro y
    rw [hμdef]
    exact contDist_smul_add n (1 / 2) (1 / 2) (deltaR n x₀) (piR n) T y
  have hhalf : ∀ y, contDist n μ T y - piR n y
      = (1 / 2) * (contDist n (deltaR n x₀) T y - piR n y) := by
    intro y
    rw [hlin y, contDist_piR n hn1 T]
    ring
  have habs : ∀ y : DyckWordN n, |contDist n μ T y - piR n y|
      = (1 / 2) * |contDist n (deltaR n x₀) T y - piR n y| := by
    intro y
    rw [hhalf y, abs_mul]
    norm_num
  have htv : tvR n (contDist n μ T) (piR n)
      = (1 / 2) * tvR n (contDist n (deltaR n x₀) T) (piR n) := by
    unfold tvR
    rw [Finset.sum_congr rfl (fun y _ => habs y), ← Finset.mul_sum]
    ring
  linarith [hmix', htv]

/-! ## §6  The discrete-time conclusion

Monotonicity of total variation along the discrete chain, and the statement of
the lazy/continuous comparison of paper §`sec:disc`.  The two are combined with
§1–§5 in `mixing_upper_of_gap` (`Dyckcert/UpperBound/MixingOfGap.lean`). -/

/-- **Total variation to the uniform law is nonincreasing along the discrete
chain.**  Proved from `UpperAssembly.tvDist_dist_le` together with
`dist_pi`. -/
lemma tvDist_dist_pi_le (n : ℕ) (hn : 1 ≤ n) (μ : DyckWordN n → ℚ) (t s : ℕ) :
    tvDist n (dist n μ (t + s)) (pi' n) ≤ tvDist n (dist n μ t) (pi' n) := by
  have h1 : dist n μ (t + s) = dist n (dist n μ t) s := by
    unfold dist
    rw [show t + s = s + t from Nat.add_comm t s, Function.iterate_add_apply]
  have h2 := UpperAssembly.tvDist_dist_le n hn (dist n μ t) (pi' n) s
  rw [dist_pi n hn s] at h2
  rw [h1]
  exact h2

/-- **The lazy/continuous comparison of paper §`sec:disc`**: the passage from a
continuous-time total-variation bound to a lazy discrete-time one.  It is proved
as `lazyContinuousComparison` (`Dyckcert/Core.lean`).

This is the comparison step of Levin–Peres–Wilmer, *Markov Chains and Mixing
Times*, 2nd ed., Theorem 20.3.  It is stated below in LPW's own shape: the
discrete chain after `m` steps against the continuous-time chain at time `m/4`.

*Why the time is rescaled.*  `P_n` is itself `1/2`-lazy — `1 − P_n(x,x) <
1/2` is the antecedent below, discharged by
`DyckCert.lazy_lt_half` — so `Q_n = 2P_n − I` is stochastic and
`P_n = (I + Q_n)/2`.  In that decomposition the law after `m` discrete steps
is the `Bin(m,1/2)`-mixture of the powers `Q_n^k`, while `contDist n · t` is
the uniformization of `P_n` *itself*, `e^{t(P_n − I)} = e^{(t/2)(Q_n − I)}`,
hence the `Pois(t/2)`-mixture of the same powers.  At `t = m` the two mixing
measures have the same mean `m/2` and differ in total variation by
`‖Bin(m,1/2) − Pois(m/2)‖_TV = O(m^{−1/2})`, so in this normalization the
mixture argument delivers the *same-time* comparison.

The form stated below asks only for the comparison at `m/4`, which is
weaker: total variation to `π` is nonincreasing in `t`
(`tvR_contDist_pi_le`), so `tvR(· at m/4) ≥ tvR(· at m)`.  This form is
implied by the literal LPW statement (discrete at `4t` against continuous at
`t`) and does not rely on this development's normalization coinciding with
theirs.  It costs only a factor `4` in the final constant.  The `1/8` absorbs
LPW's error term `η_m` for `m ≥ m₀`.

Its proof is in `Dyckcert/UpperBound/LPW.lean` (LPW Theorem 20.3(ii), in
general) and `Dyckcert/UpperBound/LPWEta.lean` (LPW Lemma 20.4 in the
quantitative form `η_m ≤ 1/8` for large `m`).

The other steps of §`sec:mixing` are proved separately: the dissipation
identity (`SectionTwelve.hasDerivAt_ent_contDens`), the entropy decay
(`SectionTwelve.ent_le_after_time`), the warm start over `ℝ`
(`warm_start_truncationR`), the `χ²`-contraction
(`SectionTwelve.chiSq_contraction`) and the continuous-time assembly
(`contMixing_delta_of`).  The comparison is used at one time per `n` only: the
passage to all larger times is supplied by `tvDist_dist_pi_le`. -/
def LazyContinuousComparison : Prop :=
  ∃ m₀ : ℕ, ∀ n : ℕ, 2 ≤ n → (∀ x : DyckWordN n, 1 - P n x x < 1 / 2) →
    ∀ x₀ : DyckWordN n, ∀ m : ℕ, m₀ ≤ m →
      (tvDist n (dist n (delta n x₀) m) (pi' n) : ℝ)
        ≤ tvR n (contDist n (deltaR n x₀) ((m : ℝ) / 4)) (piR n) + 1 / 8

end SectionTwelveAssembly
end DyckCert
