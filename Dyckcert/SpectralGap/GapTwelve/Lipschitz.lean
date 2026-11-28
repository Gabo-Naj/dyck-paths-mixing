/-
The height kernel contracts Lipschitz constants (paper: "Run
two height processes together ... the expected distance shrinks at each step by a factor
at most `(r-1)/r`").  We use the monotone one-step coupling directly on the kernel.
-/
import Dyckcert.SpectralGap.GapTwelve.Ballot
namespace DyckCert
namespace GapTwelve

open Finset

variable {n : ℕ}

/-- `ψ` is `L`-Lipschitz on the support of `H_i`. -/
def IsLipAt (n i : ℕ) (ψ : ℤ → ℝ) (L : ℝ) : Prop :=
  ∀ x y : DyckWordN n, |ψ (hgt n i x) - ψ (hgt n i y)| ≤ L * |(hgt n i x : ℝ) - hgt n i y|

lemma pUp_nonneg (i : ℕ) (h : ℤ) : 0 ≤ pUp n i h := by
  unfold pUp; positivity

lemma pUp_le_one (i : ℕ) (h : ℤ) : pUp n i h ≤ 1 := by
  unfold pUp
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast Finset.card_le_card fun z hz => by
    simp only [mem_filter, mem_univ, true_and] at hz ⊢; exact hz.1

lemma exists_up (i : ℕ) {h : ℤ} (hp : 0 < pUp n i h) :
    ∃ z : DyckWordN n, hgt n i z = h ∧ hgt n (i + 1) z = h + 1 := by
  unfold pUp at hp
  have hnum : 0 < ((univ.filter fun y : DyckWordN n =>
      hgt n i y = h ∧ hgt n (i + 1) y = h + 1).card : ℝ) := by
    by_contra hc
    push Not at hc
    have : ((univ.filter fun y : DyckWordN n =>
      hgt n i y = h ∧ hgt n (i + 1) y = h + 1).card : ℝ) = 0 := le_antisymm hc (by positivity)
    rw [this, zero_div] at hp
    exact lt_irrefl _ hp
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (by exact_mod_cast hnum)
  simp only [mem_filter, mem_univ, true_and] at hz
  exact ⟨z, hz⟩

lemma exists_down (i : ℕ) (hi : i < 2 * n) (x : DyckWordN n) (hp : pUp n i (hgt n i x) < 1) :
    ∃ z : DyckWordN n, hgt n i z = hgt n i x ∧ hgt n (i + 1) z = hgt n i x - 1 := by
  set h := hgt n i x
  have hpos : (0 : ℝ) < ((univ.filter fun y : DyckWordN n => hgt n i y = h).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨x, by simp [h]⟩
  unfold pUp at hp
  rw [div_lt_one hpos] at hp
  have hlt : (univ.filter fun y : DyckWordN n => hgt n i y = h ∧ hgt n (i + 1) y = h + 1).card
      < (univ.filter fun y : DyckWordN n => hgt n i y = h).card := by exact_mod_cast hp
  obtain ⟨z, hz1, hz2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_filter, mem_univ, true_and, not_and] at hz1 hz2
  refine ⟨z, hz1, ?_⟩
  rcases hgt_succ i hi z with e | e
  · exact absurd (by rw [e, hz1]) (hz2 hz1)
  · rw [e, hz1]

lemma lip_val {j : ℕ} {ψ : ℤ → ℝ} {L : ℝ} (hψ : IsLipAt n j ψ L) {a b : ℤ}
    (ha : ∃ z : DyckWordN n, hgt n j z = a) (hb : ∃ z : DyckWordN n, hgt n j z = b) :
    |ψ a - ψ b| ≤ L * |(a : ℝ) - b| := by
  obtain ⟨z, rfl⟩ := ha
  obtain ⟨w, rfl⟩ := hb
  exact hψ z w

/-- The decisive monotonicity of the up-step probability:
`2r (p(h) − p(h')) ≥ h' − h` for `h ≤ h'` (paper: "the last term decreases with `h`"). -/
lemma pUp_gap (i : ℕ) (hi : i < 2 * n) (x y : DyckWordN n) (hxy : hgt n i x ≤ hgt n i y) :
    ((hgt n i y : ℝ) - hgt n i x) ≤
      2 * ((2 * n - i : ℕ) : ℝ) * (pUp n i (hgt n i x) - pUp n i (hgt n i y)) := by
  have fx := pUp_formula i hi x
  have fy := pUp_formula i hi y
  have ha : (0 : ℝ) ≤ (hgt n i x : ℝ) := by
    have : (0 : ℤ) ≤ hgt n i x := x.2.1 i (by omega)
    exact_mod_cast this
  have hab : (hgt n i x : ℝ) ≤ (hgt n i y : ℝ) := by exact_mod_cast hxy
  have hr : (0 : ℝ) ≤ ((2 * n - i : ℕ) : ℝ) := by positivity
  set r : ℝ := ((2 * n - i : ℕ) : ℝ)
  set a : ℝ := (hgt n i x : ℝ)
  set b : ℝ := (hgt n i y : ℝ)
  set p := pUp n i (hgt n i x)
  set q := pUp n i (hgt n i y)
  have key : (2 * r * (p - q) - (b - a)) * ((a + 1) * (b + 1)) = (r + 1) * (b - a) := by
    linear_combination (b + 1) * fx - (a + 1) * fy
  have hpos : 0 < (a + 1) * (b + 1) := mul_pos (by linarith) (by linarith)
  have : 0 ≤ 2 * r * (p - q) - (b - a) := by
    by_contra hc
    push Not at hc
    have h1 : (2 * r * (p - q) - (b - a)) * ((a + 1) * (b + 1)) < 0 := mul_neg_of_neg_of_pos hc hpos
    have h2 : 0 ≤ (r + 1) * (b - a) := mul_nonneg (by linarith) (by linarith)
    linarith
  linarith

lemma isLipAt_congr {i : ℕ} {ψ : ℤ → ℝ} {L L' : ℝ} (h : L = L') (hψ : IsLipAt n i ψ L) :
    IsLipAt n i ψ L' := h ▸ hψ

/-- **One-step contraction**, for an ordered pair of starting heights. -/
lemma lip_one_step_le (i : ℕ) (hi : i < 2 * n) {ψ : ℤ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hψ : IsLipAt n (i + 1) ψ L) (x y : DyckWordN n) (hxy : hgt n i x ≤ hgt n i y) :
    |Kop n i (i + 1) ψ (hgt n i y) - Kop n i (i + 1) ψ (hgt n i x)| ≤
      L * (1 - 1 / ((2 * n - i : ℕ) : ℝ)) * ((hgt n i y : ℝ) - hgt n i x) := by
  rcases eq_or_lt_of_le hxy with heq | hlt
  · rw [heq]; simp
  have hpar : hgt n i x + 2 ≤ hgt n i y := by
    have px := height_parity n x.1 i hi.le
    have py := height_parity n y.1 i hi.le
    unfold hgt at hlt ⊢
    omega
  have gap := pUp_gap i hi x y hxy
  rw [Kop_one_step i hi ψ x, Kop_one_step i hi ψ y]
  have hp0 := pUp_nonneg (n := n) i (hgt n i x)
  have hp1 := pUp_le_one (n := n) i (hgt n i x)
  have hq0 := pUp_nonneg (n := n) i (hgt n i y)
  have hq1 := pUp_le_one (n := n) i (hgt n i y)
  have hr1 : (1 : ℝ) ≤ ((2 * n - i : ℕ) : ℝ) := by
    have : 1 ≤ 2 * n - i := by omega
    exact_mod_cast this
  have hd : (2 : ℝ) ≤ (hgt n i y : ℝ) - hgt n i x := by
    have : (2 : ℤ) ≤ hgt n i y - hgt n i x := by omega
    have h2 : ((2 : ℤ) : ℝ) ≤ ((hgt n i y - hgt n i x : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at h2
    exact h2
  set h := hgt n i x with hhx
  set h' := hgt n i y with hhy
  set p := pUp n i h
  set q := pUp n i h'
  set r : ℝ := ((2 * n - i : ℕ) : ℝ)
  have hpq : 0 < p - q := by
    by_contra hc
    push Not at hc
    nlinarith
  -- realisable heights after `i+1` letters
  have up_x : ∃ z : DyckWordN n, hgt n (i + 1) z = h + 1 := by
    obtain ⟨z, -, hz⟩ := exists_up i (show 0 < p by linarith); exact ⟨z, hz⟩
  have down_y : ∃ z : DyckWordN n, hgt n (i + 1) z = h' - 1 := by
    obtain ⟨z, -, hz⟩ := exists_down i hi y (show q < 1 by linarith); exact ⟨z, hz⟩
  have cast1 : ∀ a b : ℤ, ((a : ℝ) - (b : ℝ)) = ((a - b : ℤ) : ℝ) := fun a b => by push_cast; ring
  have T1 : |q * (ψ (h' + 1) - ψ (h + 1))| ≤ q * (L * ((h' : ℝ) - h)) := by
    rcases eq_or_lt_of_le hq0 with hq | hq
    · rw [← hq]; simp
    · rw [abs_mul, abs_of_nonneg hq0]
      apply mul_le_mul_of_nonneg_left _ hq0
      have up_y : ∃ z : DyckWordN n, hgt n (i + 1) z = h' + 1 := by
        obtain ⟨z, -, hz⟩ := exists_up i hq; exact ⟨z, hz⟩
      have := lip_val hψ up_y up_x
      rw [cast1, show h' + 1 - (h + 1) = h' - h by ring, ← cast1,
        abs_of_nonneg (show (0 : ℝ) ≤ (h' : ℝ) - (h : ℝ) by linarith)] at this
      exact this
  have T2 : |(p - q) * (ψ (h' - 1) - ψ (h + 1))| ≤ (p - q) * (L * ((h' : ℝ) - h - 2)) := by
    rw [abs_mul, abs_of_nonneg hpq.le]
    apply mul_le_mul_of_nonneg_left _ hpq.le
    have := lip_val hψ down_y up_x
    rw [cast1, show h' - 1 - (h + 1) = h' - h - 2 by ring, ← cast1] at this
    push_cast at this
    rw [abs_of_nonneg (show (0 : ℝ) ≤ (h' : ℝ) - (h : ℝ) - 2 by linarith)] at this
    exact this
  have T3 : |(1 - p) * (ψ (h' - 1) - ψ (h - 1))| ≤ (1 - p) * (L * ((h' : ℝ) - h)) := by
    rcases eq_or_lt_of_le (show 0 ≤ 1 - p by linarith) with hp | hp
    · rw [← hp]; simp
    · rw [abs_mul, abs_of_nonneg hp.le]
      apply mul_le_mul_of_nonneg_left _ hp.le
      have down_x : ∃ z : DyckWordN n, hgt n (i + 1) z = h - 1 := by
        obtain ⟨z, -, hz⟩ := exists_down i hi x (show p < 1 by linarith); exact ⟨z, hz⟩
      have := lip_val hψ down_y down_x
      rw [cast1, show h' - 1 - (h - 1) = h' - h by ring, ← cast1,
        abs_of_nonneg (show (0 : ℝ) ≤ (h' : ℝ) - (h : ℝ) by linarith)] at this
      exact this
  have hsplit : q * ψ (h' + 1) + (1 - q) * ψ (h' - 1) - (p * ψ (h + 1) + (1 - p) * ψ (h - 1))
      = q * (ψ (h' + 1) - ψ (h + 1)) + (p - q) * (ψ (h' - 1) - ψ (h + 1))
        + (1 - p) * (ψ (h' - 1) - ψ (h - 1)) := by ring
  rw [hsplit]
  have hfin : q * (L * ((h' : ℝ) - h)) + (p - q) * (L * ((h' : ℝ) - h - 2))
      + (1 - p) * (L * ((h' : ℝ) - h)) ≤ L * (1 - 1 / r) * ((h' : ℝ) - h) := by
    have hr0 : 0 < r := by linarith
    have h1 : ((h' : ℝ) - h) / r ≤ 2 * (p - q) := by
      rw [div_le_iff₀ hr0]; linarith
    have h2 : L * (((h' : ℝ) - h) / r) ≤ L * (2 * (p - q)) := mul_le_mul_of_nonneg_left h1 hL
    have e1 : q * (L * ((h' : ℝ) - h)) + (p - q) * (L * ((h' : ℝ) - h - 2))
        + (1 - p) * (L * ((h' : ℝ) - h)) = L * ((h' : ℝ) - h) - L * (2 * (p - q)) := by ring
    have e2 : L * (1 - 1 / r) * ((h' : ℝ) - h) = L * ((h' : ℝ) - h) - L * (((h' : ℝ) - h) / r) := by
      ring
    rw [e1, e2]
    linarith
  calc _ ≤ |q * (ψ (h' + 1) - ψ (h + 1))| + |(p - q) * (ψ (h' - 1) - ψ (h + 1))|
        + |(1 - p) * (ψ (h' - 1) - ψ (h - 1))| := abs_add_three _ _ _
    _ ≤ _ := by linarith
    _ ≤ _ := hfin

/-- **One-step contraction** (paper: "the expected distance shrinks at each step by a
factor at most `(r−1)/r`"). -/
theorem lip_one_step (i : ℕ) (hi : i < 2 * n) {ψ : ℤ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hψ : IsLipAt n (i + 1) ψ L) :
    IsLipAt n i (Kop n i (i + 1) ψ) (L * (1 - 1 / ((2 * n - i : ℕ) : ℝ))) := by
  intro x y
  rcases le_total (hgt n i x) (hgt n i y) with h | h
  · have hc : (hgt n i x : ℝ) ≤ hgt n i y := by exact_mod_cast h
    have := lip_one_step_le i hi hL hψ x y h
    rw [abs_sub_comm (Kop n i (i + 1) ψ (hgt n i x)), abs_sub_comm (hgt n i x : ℝ),
      abs_of_nonneg (show (0 : ℝ) ≤ (hgt n i y : ℝ) - hgt n i x by linarith)]
    exact this
  · have hc : (hgt n i y : ℝ) ≤ hgt n i x := by exact_mod_cast h
    have := lip_one_step_le i hi hL hψ y x h
    rw [abs_of_nonneg (show (0 : ℝ) ≤ (hgt n i x : ℝ) - hgt n i y by linarith)]
    exact this

end GapTwelve
end DyckCert
