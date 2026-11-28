/-
The Markov property of the height process (paper
"only the current height constrains the legal continuations"), proved by cut-and-paste:
two Dyck words with the same height after `c` letters can exchange their tails.
-/
import Dyckcert.SpectralGap.GapTwelve.Var
namespace DyckCert
namespace GapTwelve

open Finset

variable {n : ℕ}

/-- The height after `i` letters, as a function of the Dyck word. -/
def hgt (n i : ℕ) (x : DyckWordN n) : ℤ := height n x.1 i

/-- The raw splice: the letters of `x` before position `c`, those of `y` from `c` on. -/
def spliceW (c : ℕ) (x y : Fin (2 * n) → Bool) : Fin (2 * n) → Bool :=
  fun i => if (i : ℕ) < c then x i else y i

private lemma sgn_split (c k : ℕ) (hck : c ≤ k) (m : ℕ) (a b : ℤ) :
    (if m < k then (if m < c then a else b) else 0)
      = (if m < c then a else 0) + (if m < k then b else 0) - (if m < c then b else 0) := by
  by_cases h1 : m < c
  · have h2 : m < k := by omega
    simp [h1, h2]
  · by_cases h2 : m < k <;> simp [h1, h2]

lemma height_spliceW_le (c k : ℕ) (hk : k ≤ c) (x y : Fin (2 * n) → Bool) :
    height n (spliceW c x y) k = height n x k := by
  rw [height_eq_sum, height_eq_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : (m : ℕ) < k
  · have hc : (m : ℕ) < c := by omega
    simp [spliceW, h, hc]
  · simp [h]

lemma height_spliceW_ge (c k : ℕ) (hk : c ≤ k) (x y : Fin (2 * n) → Bool)
    (hxy : height n x c = height n y c) :
    height n (spliceW c x y) k = height n y k := by
  have e : height n (spliceW c x y) k = height n x c + height n y k - height n y c := by
    rw [height_eq_sum, height_eq_sum, height_eq_sum, height_eq_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have := sgn_split c k hk (m : ℕ) (if x m = true then (1 : ℤ) else -1)
      (if y m = true then (1 : ℤ) else -1)
    simp only [spliceW]
    by_cases h1 : (m : ℕ) < c
    · simp only [h1, if_true] at this ⊢
      exact this
    · simp only [h1, if_false] at this ⊢
      exact this
  rw [e, hxy]
  ring

lemma isDyck_spliceW (c : ℕ) (x y : DyckWordN n) (hxy : hgt n c x = hgt n c y) :
    IsDyck n (spliceW c x.1 y.1) := by
  refine ⟨fun k hk => ?_, ?_⟩
  · rcases le_total k c with h | h
    · rw [height_spliceW_le c k h]; exact x.2.1 k hk
    · rw [height_spliceW_ge c k h _ _ hxy]; exact y.2.1 k hk
  · rcases le_total (2 * n) c with h | h
    · rw [height_spliceW_le c _ h]; exact x.2.2
    · rw [height_spliceW_ge c _ h _ _ hxy]; exact y.2.2

/-- The splice of two Dyck words with the same height after `c` letters (and `x` itself
otherwise). -/
def splice (c : ℕ) (x y : DyckWordN n) : DyckWordN n :=
  if h : hgt n c x = hgt n c y then ⟨spliceW c x.1 y.1, isDyck_spliceW c x y h⟩ else x

lemma splice_val (c : ℕ) {x y : DyckWordN n} (h : hgt n c x = hgt n c y) :
    (splice c x y).1 = spliceW c x.1 y.1 := by
  simp [splice, h]

lemma splice_of_ne (c : ℕ) {x y : DyckWordN n} (h : hgt n c x ≠ hgt n c y) :
    splice c x y = x := by
  simp [splice, h]

lemma hgt_splice (c : ℕ) {x y : DyckWordN n} (h : hgt n c x = hgt n c y) :
    hgt n c (splice c x y) = hgt n c x := by
  unfold hgt
  rw [splice_val c h, height_spliceW_le c c le_rfl]

lemma splice_lt (c : ℕ) {x y : DyckWordN n} (h : hgt n c x = hgt n c y) (i : Fin (2 * n))
    (hi : (i : ℕ) < c) : (splice c x y).1 i = x.1 i := by
  rw [splice_val c h]; simp [spliceW, hi]

lemma splice_ge (c : ℕ) {x y : DyckWordN n} (h : hgt n c x = hgt n c y) (i : Fin (2 * n))
    (hi : c ≤ (i : ℕ)) : (splice c x y).1 i = y.1 i := by
  rw [splice_val c h]; simp [spliceW, Nat.not_lt.mpr hi]

/-- The pair map `(x, y) ↦ (splice x y, splice y x)`: exchange the tails. -/
def tailSwap (c : ℕ) (p : DyckWordN n × DyckWordN n) : DyckWordN n × DyckWordN n :=
  (splice c p.1 p.2, splice c p.2 p.1)

lemma tailSwap_involutive (c : ℕ) : Function.Involutive (tailSwap (n := n) c) := by
  rintro ⟨x, y⟩
  by_cases h : hgt n c x = hgt n c y
  · have h1 := hgt_splice c h
    have h2 := hgt_splice c h.symm
    have h12 : hgt n c (splice c x y) = hgt n c (splice c y x) := by rw [h1, h2, h]
    simp only [tailSwap, Prod.mk.injEq]
    constructor
    · apply Subtype.ext
      funext i
      rcases Nat.lt_or_ge (i : ℕ) c with hi | hi
      · rw [splice_lt c h12 i hi, splice_lt c h i hi]
      · rw [splice_ge c h12 i hi, splice_ge c h.symm i hi]
    · apply Subtype.ext
      funext i
      rcases Nat.lt_or_ge (i : ℕ) c with hi | hi
      · rw [splice_lt c h12.symm i hi, splice_lt c h.symm i hi]
      · rw [splice_ge c h12.symm i hi, splice_ge c h i hi]
  · simp [tailSwap, splice_of_ne c h, splice_of_ne c (Ne.symm h)]

/-- `W` reads only the letters before position `c`. -/
def DependsBelow (c : ℕ) (W : DyckWordN n → ℝ) : Prop :=
  ∀ x y : DyckWordN n, (∀ i : Fin (2 * n), (i : ℕ) < c → x.1 i = y.1 i) → W x = W y

/-- `Z` reads only the height after `c` letters and the letters from position `c` on. -/
def DependsAbove (c : ℕ) (Z : DyckWordN n → ℝ) : Prop :=
  ∀ x y : DyckWordN n, hgt n c x = hgt n c y →
    (∀ i : Fin (2 * n), c ≤ (i : ℕ) → x.1 i = y.1 i) → Z x = Z y

/-- **The Markov property at a cut** (paper eq. (height-cov), one cut): for `W` a function
of the first `c` letters and `Z` a function of the height after `c` letters and the
remaining letters, `E[W Z] = E[W · E[Z | H_c]]`. -/
theorem markov_cut (c : ℕ) (W Z : DyckWordN n → ℝ) (hW : DependsBelow c W)
    (hZ : DependsAbove c Z) :
    ∑ x, W x * Z x = ∑ x, W x * condAvg n (hgt n c) Z x := by
  set κ := hgt n c with hκ
  set F : DyckWordN n × DyckWordN n → ℝ :=
    fun p => if κ p.2 = κ p.1 then W p.1 * Z p.1 / ccard κ p.1 else 0 with hF
  set G : DyckWordN n × DyckWordN n → ℝ :=
    fun p => if κ p.2 = κ p.1 then W p.1 * Z p.2 / ccard κ p.1 else 0 with hG
  have hL : ∑ x, W x * Z x = ∑ p, F p := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hF]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc := ccard_pos κ x
    unfold ccard at hc ⊢
    field_simp
  have hR : ∑ x, W x * condAvg n κ Z x = ∑ p, G p := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hG]
    rw [condAvg_eq_sum, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  have hFG : ∀ p, F (tailSwap c p) = G p := by
    rintro ⟨x, y⟩
    by_cases h : κ x = κ y
    · have h1 : κ (splice c x y) = κ x := hgt_splice c h
      have h2 : κ (splice c y x) = κ y := hgt_splice c h.symm
      simp only [hF, hG, tailSwap]
      rw [if_pos (by rw [h1, h2, h]), if_pos h.symm, ccard_congr κ h1]
      have hWx : W (splice c x y) = W x := hW _ _ fun i hi => splice_lt c h i hi
      have hZy : Z (splice c x y) = Z y :=
        hZ _ _ (h1.trans h) fun i hi => splice_ge c h i hi
      rw [hWx, hZy]
    · simp only [hF, hG, tailSwap, splice_of_ne c h, splice_of_ne c (Ne.symm h)]
      rw [if_neg (Ne.symm h), if_neg (Ne.symm h)]
  rw [hL, hR]
  rw [← Equiv.sum_comp ((tailSwap_involutive c).toPerm _) F]
  exact Finset.sum_congr rfl fun p _ => hFG p

end GapTwelve
end DyckCert
