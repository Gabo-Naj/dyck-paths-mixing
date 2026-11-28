/-
Two ingredients of the upper bound, proved from scratch.

* §1 **Uniform laziness** (paper eq. `eq:lazy`):
  `1 − P_n(x,x) ≤ (n−1)²/(n(2n−1)) < 1/2`, used in §`sec:disc` to write
  `P_n = (I + Q_n)/2`.

* §2 **Warm start by truncation** (paper §`sec:mixing`): `warm_start_truncation`,
  proved together with the convexity, truncation-mass, second-moment and
  conditioning lemmas it needs.
-/
import Dyckcert.SpectralGap.GapUpper
namespace DyckCert

open Finset

/-! ## §1  Uniform laziness -/

/-- A Dyck word ends with a down-step: otherwise `height (2n) = height (2n−1) + 1`
would force `height (2n−1) = −1`. -/
lemma dyck_last_false' (n : ℕ) (hn : 1 ≤ n) (w : Fin (2 * n) → Bool)
    (hw : IsDyck n w) (hlt : 2 * n - 1 < 2 * n) :
    w ⟨2 * n - 1, hlt⟩ = false := by
  have hstep := height_succ n w (2 * n - 1) hlt
  rw [show 2 * n - 1 + 1 = 2 * n by omega, hw.2] at hstep
  have hpos := hw.1 (2 * n - 1) (by omega)
  cases hb : w ⟨2 * n - 1, hlt⟩
  · rfl
  · rw [hb] at hstep; simp at hstep; omega

/-- The number of up-steps of a Dyck word other than the (forced) first
letter is `n − 1`. -/
lemma card_interior_true (n : ℕ) (hn : 1 ≤ n) (x : DyckWordN n) :
    (univ.filter fun i : Fin (2 * n) => x.1 i = true ∧ (i : ℕ) ≠ 0).card = n - 1 := by
  have h0 : (0 : ℕ) < 2 * n := by omega
  have hmem : (⟨0, h0⟩ : Fin (2 * n)) ∈ univ.filter fun i : Fin (2 * n) => x.1 i = true := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact dyck_zero_true n x.1 x.2 h0
  have hset : (univ.filter fun i : Fin (2 * n) => x.1 i = true ∧ (i : ℕ) ≠ 0)
      = (univ.filter fun i : Fin (2 * n) => x.1 i = true).erase ⟨0, h0⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun hc => h2 (by rw [hc]), h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun hc => h1 (Fin.ext hc)⟩
  rw [hset, Finset.card_erase_of_mem hmem, card_true_of_isDyck x.1 x.2]

/-- The number of down-steps of a Dyck word other than the (forced) last
letter is `n − 1`. -/
lemma card_interior_false (n : ℕ) (hn : 1 ≤ n) (x : DyckWordN n) :
    (univ.filter fun i : Fin (2 * n) => x.1 i = false ∧ (i : ℕ) ≠ 2 * n - 1).card
      = n - 1 := by
  have hlt : 2 * n - 1 < 2 * n := by omega
  have hmem : (⟨2 * n - 1, hlt⟩ : Fin (2 * n))
      ∈ univ.filter fun i : Fin (2 * n) => x.1 i = false := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact dyck_last_false' n hn x.1 x.2 hlt
  have hset : (univ.filter fun i : Fin (2 * n) => x.1 i = false ∧ (i : ℕ) ≠ 2 * n - 1)
      = (univ.filter fun i : Fin (2 * n) => x.1 i = false).erase ⟨2 * n - 1, hlt⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun hc => h2 (by rw [hc]), h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun hc => h1 (Fin.ext hc)⟩
  have htot := card_filter_true_add_false (2 * n) x.1
  have htrue := card_true_of_isDyck x.1 x.2
  rw [hset, Finset.card_erase_of_mem hmem]
  omega

/-- **Structure of a non-loop proposal.**  If the proposal `i < j` actually
moves `x`, then it swaps two *different* letters, and it involves neither the
first coordinate (forced `U`, in `x` and in the swapped word alike) nor the
last (forced `D`). -/
lemma nonloop_props (n : ℕ) (hn : 1 ≤ n) (x : DyckWordN n) (i j : Fin (2 * n))
    (hne : step n x i j ≠ x) :
    x.1 i ≠ x.1 j ∧ (i : ℕ) ≠ 0 ∧ (j : ℕ) ≠ 2 * n - 1 := by
  have hlegal : IsDyck n (swapWord n x.1 i j) := by
    by_contra hc
    exact hne (step_eq_of_illegal x i j hc)
  have hletters : x.1 i ≠ x.1 j := fun hc => hne (step_eq_self_of_eq x i j hc)
  refine ⟨hletters, ?_, ?_⟩
  · intro hc
    have h0 : (0 : ℕ) < 2 * n := by omega
    have hi : i = (⟨0, h0⟩ : Fin (2 * n)) := Fin.ext hc
    have hs := dyck_zero_true n (swapWord n x.1 i j) hlegal h0
    rw [← hi] at hs
    have hsj : swapWord n x.1 i j i = x.1 j := by
      simp only [swapWord, Function.comp_apply, Equiv.swap_apply_left]
    rw [hsj] at hs
    have hxi := dyck_zero_true n x.1 x.2 h0
    rw [← hi] at hxi
    exact hletters (by rw [hxi, hs])
  · intro hc
    have hlt : 2 * n - 1 < 2 * n := by omega
    have hj : j = (⟨2 * n - 1, hlt⟩ : Fin (2 * n)) := Fin.ext hc
    have hs := dyck_last_false' n hn (swapWord n x.1 i j) hlegal hlt
    rw [← hj] at hs
    have hsi : swapWord n x.1 i j j = x.1 i := by
      simp only [swapWord, Function.comp_apply, Equiv.swap_apply_right]
    rw [hsi] at hs
    have hxj := dyck_last_false' n hn x.1 x.2 hlt
    rw [← hj] at hxj
    exact hletters (by rw [hs, hxj])

/-- **Counting the non-loop proposals.**  Each of them pairs one of the `n−1`
interior up-steps with one of the `n−1` interior down-steps, and the unordered
pair determines the proposal; hence there are at most `(n−1)²` of them. -/
lemma card_nonloop_le (n : ℕ) (hn : 1 ≤ n) (x : DyckWordN n) :
    (univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
        p.1 < p.2 ∧ step n x p.1 p.2 ≠ x).card ≤ (n - 1) * (n - 1) := by
  classical
  have hcard :
      ((univ.filter fun i : Fin (2 * n) => x.1 i = true ∧ (i : ℕ) ≠ 0) ×ˢ
        (univ.filter fun i : Fin (2 * n) =>
          x.1 i = false ∧ (i : ℕ) ≠ 2 * n - 1)).card = (n - 1) * (n - 1) := by
    rw [Finset.card_product, card_interior_true n hn x, card_interior_false n hn x]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn
    (fun p => if x.1 p.1 = true then (p.1, p.2) else (p.2, p.1)) ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hij, hne⟩ := hp
    obtain ⟨hlet, h0, hl⟩ := nonloop_props n hn x i j hne
    have hijn : (i : ℕ) < (j : ℕ) := hij
    have hjn : (j : ℕ) < 2 * n := j.isLt
    cases hb : x.1 i
    · have hj : x.1 j = true := by
        cases hc : x.1 j
        · exact absurd (by rw [hb, hc]) hlet
        · rfl
      simp only [hb, Finset.mem_coe, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and, Bool.false_eq_true, if_false]
      exact ⟨⟨hj, by omega⟩, by omega⟩
    · have hj : x.1 j = false := by
        cases hc : x.1 j
        · rfl
        · exact absurd (by rw [hb, hc]) hlet
      simp only [hb, Finset.mem_coe, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and, if_true]
      exact ⟨h0, hj, hl⟩
  · rintro ⟨i, j⟩ hp ⟨k, l⟩ hq heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have a1 : (i : ℕ) < (j : ℕ) := hp.1
    have a2 : (k : ℕ) < (l : ℕ) := hq.1
    cases hb : x.1 i <;> cases hc : x.1 k <;>
      simp only [hb, hc, Bool.false_eq_true, if_false, if_true, Prod.mk.injEq] at heq
    · exact Prod.ext heq.2 heq.1
    · exfalso
      rw [heq.1] at a1
      rw [heq.2] at a1
      omega
    · exfalso
      rw [← heq.1] at a2
      rw [← heq.2] at a2
      omega
    · exact Prod.ext heq.1 heq.2

/-- Loop proposals and non-loop proposals partition the `n(2n−1)` proposals. -/
lemma card_loop_add_nonloop (n : ℕ) (x : DyckWordN n) :
    (univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
        p.1 < p.2 ∧ step n x p.1 p.2 = x).card
      + (univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
        p.1 < p.2 ∧ step n x p.1 p.2 ≠ x).card = numPairs n := by
  classical
  have h1 : (univ.filter fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2).filter
        (fun p => step n x p.1 p.2 = x)
      = univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
          p.1 < p.2 ∧ step n x p.1 p.2 = x := by
    rw [Finset.filter_filter]
  have h2 : (univ.filter fun p : Fin (2 * n) × Fin (2 * n) => p.1 < p.2).filter
        (fun p => ¬ (step n x p.1 p.2 = x))
      = univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
          p.1 < p.2 ∧ step n x p.1 p.2 ≠ x := by
    rw [Finset.filter_filter]
  rw [← h1, ← h2, Finset.card_filter_add_card_filter_not]
  exact card_pairs n

/-- The number of proposals, as a rational number. -/
lemma numPairs_cast (n : ℕ) (hn : 1 ≤ n) :
    ((numPairs n : ℕ) : ℚ) = (n : ℚ) * (2 * (n : ℚ) - 1) := by
  have h : (1 : ℕ) ≤ 2 * n := by omega
  unfold numPairs
  rw [Nat.cast_mul, Nat.cast_sub h]
  push_cast
  ring

lemma numPairs_pos (n : ℕ) (hn : 1 ≤ n) : (0 : ℚ) < ((numPairs n : ℕ) : ℚ) := by
  have : 0 < numPairs n := by
    unfold numPairs
    exact Nat.mul_pos (by omega) (by omega)
  exact_mod_cast this

/-- **Uniform laziness** (paper eq. `eq:lazy`).  At every state, the chain
rejects all but at most `(n−1)²` of its `n(2n−1)` proposals. -/
theorem one_sub_P_self_le (n : ℕ) (hn : 1 ≤ n) (x : DyckWordN n) :
    1 - P n x x ≤ ((n : ℚ) - 1) ^ 2 / ((n : ℚ) * (2 * (n : ℚ) - 1)) := by
  classical
  have hNpos := numPairs_pos n hn
  have hNne : ((numPairs n : ℕ) : ℚ) ≠ 0 := ne_of_gt hNpos
  have hsum := card_loop_add_nonloop n x
  have hle := card_nonloop_le n hn x
  have hsumQ : ((univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
        p.1 < p.2 ∧ step n x p.1 p.2 = x).card : ℚ)
      + ((univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
        p.1 < p.2 ∧ step n x p.1 p.2 ≠ x).card : ℚ)
      = ((numPairs n : ℕ) : ℚ) := by exact_mod_cast hsum
  have hcast : (((n - 1) * (n - 1) : ℕ) : ℚ) = ((n : ℚ) - 1) ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_sub hn]
    push_cast
    ring
  have hleQ : ((univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
        p.1 < p.2 ∧ step n x p.1 p.2 ≠ x).card : ℚ) ≤ ((n : ℚ) - 1) ^ 2 := by
    rw [← hcast]
    exact_mod_cast hle
  have hstep : 1 - P n x x
      = ((univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
          p.1 < p.2 ∧ step n x p.1 p.2 ≠ x).card : ℚ) / ((numPairs n : ℕ) : ℚ) := by
    unfold P
    field_simp
    linarith [hsumQ]
  have key : ∀ a b c : ℚ, 0 < c → a ≤ b → a / c ≤ b / c := by
    intro a b c hc hab
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hab (le_of_lt (inv_pos.mpr hc))
  rw [hstep, ← numPairs_cast n hn]
  exact key _ _ _ hNpos hleQ

/-- The laziness bound in its usable form: the chain stays put with probability
`> 1/2`, at every state and for every `n ≥ 1`. -/
theorem lazy_lt_half (n : ℕ) (hn : 1 ≤ n) (x : DyckWordN n) :
    1 - P n x x < 1 / 2 := by
  have h := one_sub_P_self_le n hn x
  have hn1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hd : (0 : ℚ) < (n : ℚ) * (2 * (n : ℚ) - 1) := by nlinarith
  have hdne : ((n : ℚ) * (2 * (n : ℚ) - 1)) ≠ 0 := ne_of_gt hd
  have hnum : ((n : ℚ) - 1) ^ 2 < ((n : ℚ) * (2 * (n : ℚ) - 1)) / 2 := by nlinarith
  have hkey : ((n : ℚ) - 1) ^ 2 / ((n : ℚ) * (2 * (n : ℚ) - 1)) < 1 / 2 := by
    calc ((n : ℚ) - 1) ^ 2 / ((n : ℚ) * (2 * (n : ℚ) - 1))
        = ((n : ℚ) - 1) ^ 2 * ((n : ℚ) * (2 * (n : ℚ) - 1))⁻¹ := div_eq_mul_inv _ _
      _ < (((n : ℚ) * (2 * (n : ℚ) - 1)) / 2) * ((n : ℚ) * (2 * (n : ℚ) - 1))⁻¹ :=
          mul_lt_mul_of_pos_right hnum (inv_pos.mpr hd)
      _ = 1 / 2 := by
          rw [div_mul_eq_mul_div, mul_inv_cancel₀ hdne]
  linarith

/-- Equivalently: the holding probability exceeds `1/2`. -/
theorem half_lt_P_self (n : ℕ) (hn : 1 ≤ n) (x : DyckWordN n) :
    1 / 2 < P n x x := by
  have := lazy_lt_half n hn x
  linarith

/-! ## §2  Warm start by truncation (paper §`sec:mixing`)

Elementary convexity toolkit first. -/

/-- `φ(u) = u log u − u + 1 ≥ 0` for `u ≥ 0`.  (With Lean's `log 0 = 0` this
reads `φ(0) = 1 ≥ 0`, consistent with the limit.) -/
lemma phi_nonneg (u : ℝ) (hu : 0 ≤ u) : 0 ≤ u * Real.log u - u + 1 := by
  rcases eq_or_lt_of_le hu with h | h
  · rw [← h]
    norm_num
  · have h1 : Real.log (1 / u) ≤ 1 / u - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div one_ne_zero (ne_of_gt h), Real.log_one] at h1
    have h2 : u * (-Real.log u) ≤ u * (1 / u - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hu
    have h3 : u * (1 / u - 1) = 1 - u := by field_simp
    rw [h3] at h2
    nlinarith [h2]

/-- `log(e n) ≥ 1` for `n ≥ 2`. -/
lemma one_le_log_en (n : ℕ) (hn : 2 ≤ n) : 1 ≤ Real.log (Real.exp 1 * (n : ℝ)) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : Real.log (Real.exp 1 * (n : ℝ)) = 1 + Real.log (n : ℝ) := by
    rw [Real.log_mul (Real.exp_ne_zero 1) (by linarith), Real.log_exp]
  have h2 : (0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  linarith

/-- **Truncation mass estimate.**  If `f ≥ 0` is a density (`Σ f = |Ω|`) and
`log K ≥ 1 + c`, then the mass carried above the level `K` is controlled by
the entropy: `c · Σ_{f > K} f ≤ Σ f log f`. -/
lemma truncation_mass_le (n : ℕ) (f : DyckWordN n → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hfsum : ∑ x, f x = (Fintype.card (DyckWordN n) : ℝ))
    (K c : ℝ) (hKpos : 0 < K) (hK : 1 + c ≤ Real.log K) :
    c * (∑ x ∈ univ.filter (fun x => K < f x), f x)
      ≤ ∑ x, f x * Real.log (f x) := by
  classical
  have hphi : ∀ x, 0 ≤ f x * Real.log (f x) - f x + 1 := fun x => phi_nonneg _ (hf0 x)
  have hsum_phi : ∑ x, (f x * Real.log (f x) - f x + 1)
      = ∑ x, f x * Real.log (f x) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hfsum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  have hpt : ∀ x ∈ univ.filter (fun x => K < f x),
      c * f x ≤ f x * Real.log (f x) - f x + 1 := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hxK : K < f x := hx.2
    have hfx : 0 < f x := lt_trans hKpos hxK
    have hlog : 1 + c ≤ Real.log (f x) :=
      le_trans hK (Real.log_le_log hKpos hxK.le)
    have h2 : f x * (1 + c) ≤ f x * Real.log (f x) :=
      mul_le_mul_of_nonneg_left hlog hfx.le
    have e : f x * (1 + c) = f x + c * f x := by ring
    linarith [h2, e]
  calc c * (∑ x ∈ univ.filter (fun x => K < f x), f x)
      = ∑ x ∈ univ.filter (fun x => K < f x), c * f x := by rw [Finset.mul_sum]
    _ ≤ ∑ x ∈ univ.filter (fun x => K < f x), (f x * Real.log (f x) - f x + 1) :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ x, (f x * Real.log (f x) - f x + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun x _ _ => hphi x)
    _ = ∑ x, f x * Real.log (f x) := hsum_phi

/-- Monotonicity of `· / c` for `c > 0` (spelled out to avoid name churn). -/
lemma div_le_div_right_aux {a b c : ℝ} (hc : 0 < c) (hab : a ≤ b) : a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hab (le_of_lt (inv_pos.mpr hc))

/-- **Second moment from a sup bound.**  If `0 ≤ g ≤ B` and `g` is a density
(`Σ g = |Ω|`), then `E_π[g²] ≤ B`. -/
lemma second_moment_le (n : ℕ) (g : DyckWordN n → ℝ) (B : ℝ)
    (hg0 : ∀ x, 0 ≤ g x) (hgB : ∀ x, g x ≤ B)
    (hgsum : ∑ x, g x = (Fintype.card (DyckWordN n) : ℝ))
    (hMn : 0 < Fintype.card (DyckWordN n)) :
    (∑ x, (g x) ^ 2 / (Fintype.card (DyckWordN n) : ℝ)) ≤ B := by
  have hM : (0 : ℝ) < (Fintype.card (DyckWordN n) : ℝ) := by exact_mod_cast hMn
  rw [← Finset.sum_div, div_le_iff₀ hM]
  calc ∑ x, (g x) ^ 2 ≤ ∑ x, B * g x := by
        refine Finset.sum_le_sum fun x _ => ?_
        have h := mul_le_mul_of_nonneg_right (hgB x) (hg0 x)
        nlinarith [h]
    _ = B * ∑ x, g x := by rw [Finset.mul_sum]
    _ = B * (Fintype.card (DyckWordN n) : ℝ) := by rw [hgsum]

/-- **Conditioning off a small set.**  If `p = μ(E) ≤ 1/32`, then `ν = μ(· | Eᶜ)`
(zero on `E`, `μ x / (1 − p)` off `E`) is a probability vector with
`tvDist n μ ν ≤ 1/32`. -/
lemma cond_off_measure (n : ℕ) (μ : DyckWordN n → ℚ) (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ1 : ∑ x, μ x = 1) (E : Finset (DyckWordN n)) (p : ℚ)
    (hp : p = ∑ x ∈ E, μ x) (hple : p ≤ 1 / 32) :
    (∀ x, 0 ≤ (if x ∈ E then (0 : ℚ) else μ x / (1 - p))) ∧
      (∑ x, (if x ∈ E then (0 : ℚ) else μ x / (1 - p))) = 1 ∧
      tvDist n μ (fun x => if x ∈ E then (0 : ℚ) else μ x / (1 - p)) ≤ 1 / 32 := by
  classical
  have hp0 : (0 : ℚ) ≤ p := by rw [hp]; exact Finset.sum_nonneg fun x _ => hμ0 x
  have hq : (0 : ℚ) < 1 - p := by linarith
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
        |μ x - (if x ∈ E then (0 : ℚ) else μ x / (1 - p))|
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
    simp only [tvDist]
    rw [Finset.sum_congr rfl (fun x (_ : x ∈ (univ : Finset (DyckWordN n))) => habs x),
      Finset.sum_ite, hE1, hE2, ← Finset.sum_mul, hcompl, ← hp, e2]
    linarith

/-- **Warm start by truncation** (paper §`sec:mixing`): entropy `≤ A log(en)` yields a
conditioned measure at `χ²`-distance `poly(n)` and TV-distance `≤ 1/32`.

NOTE: the conclusion below bounds the second moment `E_π[g²]` (with
`g = dν/dπ`) rather than the paper's `χ² = E_π[g²] − 1`.  The two differ by
the additive constant `1`, which is immaterial since the exponent `C` in the
bound `(en)^C` is existentially quantified. -/
theorem warm_start_truncation (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ μ : DyckWordN n → ℚ,
      (∀ x, 0 ≤ μ x) → (∑ x, μ x) = 1 →
      ent n (fun x => (μ x : ℝ) * Fintype.card (DyckWordN n)) ≤
        A * Real.log (Real.exp 1 * n) →
      ∃ ν : DyckWordN n → ℚ, (∀ x, 0 ≤ ν x) ∧ (∑ x, ν x) = 1 ∧
        tvDist n μ ν ≤ 1 / 32 ∧
        (∑ x, ((ν x : ℝ) * Fintype.card (DyckWordN n)) ^ 2 /
          Fintype.card (DyckWordN n)) ≤ (Real.exp 1 * n) ^ C := by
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
    fun x => (μ x : ℝ) * (Fintype.card (DyckWordN n) : ℝ) with hfdef
  have hf0 : ∀ x, 0 ≤ f x := by
    intro x
    have h : (0 : ℝ) ≤ (μ x : ℝ) := by exact_mod_cast hμ0 x
    exact mul_nonneg h hM.le
  have hμR : ∑ x, ((μ x : ℝ)) = 1 := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) hμ1
    push_cast at h
    exact h
  have hfsum : ∑ x, f x = (Fintype.card (DyckWordN n) : ℝ) := by
    simp only [hfdef]
    rw [← Finset.sum_mul, hμR, one_mul]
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
  set p : ℚ := ∑ x ∈ univ.filter (fun x => K < f x), μ x with hpdef
  have hpR : (p : ℝ) = (∑ x ∈ univ.filter (fun x => K < f x), f x)
      / (Fintype.card (DyckWordN n) : ℝ) := by
    rw [hpdef]
    push_cast
    simp only [hfdef]
    rw [← Finset.sum_mul, mul_div_assoc, div_self hM.ne', mul_one]
  have hpleR : (p : ℝ) ≤ 1 / 32 := by
    rw [hpR, div_le_iff₀ hM]
    linarith [hSle]
  have hple : p ≤ 1 / 32 := by
    have h2 : ((p : ℝ)) ≤ ((1 / 32 : ℚ) : ℝ) := by push_cast; linarith [hpleR]
    exact_mod_cast h2
  have hqR : (0 : ℝ) < 1 - (p : ℝ) := by linarith
  obtain ⟨hν0, hνsum, hνtv⟩ :=
    cond_off_measure n μ hμ0 hμ1 (univ.filter (fun x => K < f x)) p hpdef hple
  obtain ⟨ν, hνdef⟩ : ∃ ν : DyckWordN n → ℚ, ν =
      fun x => if x ∈ univ.filter (fun x => K < f x) then (0 : ℚ)
        else μ x / (1 - p) := ⟨_, rfl⟩
  have hν0' : ∀ x, 0 ≤ ν x := by simp only [hνdef]; exact hν0
  have hνsum' : ∑ x, ν x = 1 := by simp only [hνdef]; exact hνsum
  have hνtv' : tvDist n μ ν ≤ 1 / 32 := by rw [hνdef]; exact hνtv
  refine ⟨ν, hν0', hνsum', hνtv', ?_⟩
  have hg0 : ∀ x : DyckWordN n,
      0 ≤ (ν x : ℝ) * (Fintype.card (DyckWordN n) : ℝ) := by
    intro x
    have h : (0 : ℝ) ≤ (ν x : ℝ) := by exact_mod_cast hν0' x
    exact mul_nonneg h hM.le
  have hgB : ∀ x : DyckWordN n,
      (ν x : ℝ) * (Fintype.card (DyckWordN n) : ℝ) ≤ K / (1 - (p : ℝ)) := by
    intro x
    by_cases h : K < f x
    · have hx : ν x = 0 := by
        simp only [hνdef]
        rw [if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)]
      rw [hx, Rat.cast_zero, zero_mul]
      exact le_of_lt (div_pos hKpos hqR)
    · have hx : ν x = μ x / (1 - p) := by
        simp only [hνdef]
        rw [if_neg (show x ∉ (univ : Finset (DyckWordN n)).filter (fun y => K < f y)
          from fun hc => h (Finset.mem_filter.mp hc).2)]
      have hfx : f x ≤ K := not_lt.mp h
      rw [hx]
      have e : ((μ x / (1 - p) : ℚ) : ℝ) * (Fintype.card (DyckWordN n) : ℝ)
          = f x / (1 - (p : ℝ)) := by
        simp only [hfdef]
        push_cast
        rw [div_mul_eq_mul_div]
      rw [e]
      exact div_le_div_right_aux hqR hfx
  have hgsum : ∑ x, (ν x : ℝ) * (Fintype.card (DyckWordN n) : ℝ)
      = (Fintype.card (DyckWordN n) : ℝ) := by
    rw [← Finset.sum_mul]
    have h1 : ∑ x, ((ν x : ℝ)) = 1 := by
      have h := congrArg (fun q : ℚ => (q : ℝ)) hνsum'
      push_cast at h
      exact h
    rw [h1, one_mul]
  refine (second_moment_le n (fun x => (ν x : ℝ) * (Fintype.card (DyckWordN n) : ℝ))
    (K / (1 - (p : ℝ))) hg0 hgB hgsum hMn).trans ?_
  have h31 : (31 : ℝ) / 32 ≤ 1 - (p : ℝ) := by linarith
  have hstep1 : K / (1 - (p : ℝ)) ≤ 32 * K / 31 := by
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

end DyckCert
