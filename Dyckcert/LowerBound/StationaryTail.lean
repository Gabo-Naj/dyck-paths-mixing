/-
Helpers for the target `stationary_midHeight_tail`.

Route: the midpoint-height event forces the first half to carry `s ≥ (n+L)/2`
up-steps; such Dyck words inject into pairs of half-subsets, counted by
`(n.choose s)²`; each such square is at most `centralBinom n` (single
Vandermonde term) times a Gaussian factor from the telescoped ratio bound
`choose n (m+i) ≤ choose n m · exp(−i²/2n)`; the denominator is bounded below
via the injection of mathlib's Dyck words (`catalan n` of them) into ours.

The constants here are `Ca = 2`, `Cb = 16`: RHS `(n+1)^2 * exp(−L²/(16n))`. The paper's
exact form is in `Dyckcert/LowerBound/StatHeightExact.lean`.
-/
import Dyckcert.LowerBound.Drift
namespace DyckCert

open Finset

/-- Single Vandermonde term: `(n.choose k)² ≤ centralBinom n`. -/
lemma sq_choose_le_centralBinom (n k : ℕ) (hk : k ≤ n) :
    n.choose k ^ 2 ≤ n.centralBinom := by
  rw [Nat.centralBinom_eq_two_mul_choose, ← Nat.sum_range_choose_sq]
  exact Finset.single_le_sum (f := fun i => n.choose i ^ 2)
    (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))

/-- One-step ratio bound past the middle:
`choose n (j+1) ≤ choose n j · exp(−(2j+1−n)/(2n))` for `n ≤ 2j`. -/
lemma choose_succ_le_exp_mul (n j : ℕ) (hn : 1 ≤ n) (hj : n ≤ 2 * j) :
    (n.choose (j + 1) : ℝ) ≤
      (n.choose j : ℝ) * Real.exp (-(2 * (j : ℝ) + 1 - n) / (2 * n)) := by
  by_cases hjn : n ≤ j
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero]
    positivity
  · rw [not_le] at hjn
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcj : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hjn
    have hcn : (n : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast hj
    have hid : (n.choose (j + 1) : ℝ) * ((j : ℝ) + 1)
        = (n.choose j : ℝ) * ((n : ℝ) - j) := by
      have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq n j)
      push_cast [Nat.cast_sub hjn.le] at h
      convert h using 2
    have hkey : (1 - (2 * (j : ℝ) + 1 - n) / (2 * n)) - ((n : ℝ) - j) / ((j : ℝ) + 1)
        = ((2 * n - 1 - j) * (2 * j - n + 1)) / ((2 * n) * (j + 1)) := by
      field_simp
      ring
    have hnum : (0 : ℝ) ≤ (2 * (n : ℝ) - 1 - j) * (2 * (j : ℝ) - n + 1) := by
      apply mul_nonneg <;> linarith
    have hden : (0 : ℝ) < (2 * (n : ℝ)) * ((j : ℝ) + 1) := by positivity
    have hfrac : ((n : ℝ) - j) / ((j : ℝ) + 1) ≤
        Real.exp (-(2 * (j : ℝ) + 1 - n) / (2 * n)) := by
      have h1 := div_nonneg hnum hden.le
      rw [← hkey] at h1
      have h2 := Real.add_one_le_exp (-(2 * (j : ℝ) + 1 - n) / (2 * n))
      have h3 : -(2 * (j : ℝ) + 1 - n) / (2 * n) = -((2 * (j : ℝ) + 1 - n) / (2 * n)) := by
        ring
      rw [h3] at h2 ⊢
      linarith
    have hcalc : (n.choose (j + 1) : ℝ)
        = (n.choose j : ℝ) * (((n : ℝ) - j) / ((j : ℝ) + 1)) := by
      rw [mul_div_assoc']
      rw [eq_div_iff hj1.ne']
      exact hid
    rw [hcalc]
    exact mul_le_mul_of_nonneg_left hfrac (by positivity)

/-- Telescoped Gaussian bound: for `n ≤ 2m`,
`choose n (m+i) ≤ choose n m · exp(−i²/(2n))`. -/
lemma choose_add_le_exp_mul (n m : ℕ) (hn : 1 ≤ n) (hm : n ≤ 2 * m) :
    ∀ i : ℕ, (n.choose (m + i) : ℝ) ≤
      (n.choose m : ℝ) * Real.exp (-((i : ℝ) ^ 2) / (2 * n)) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    have hstep := choose_succ_le_exp_mul n (m + i) hn (by omega)
    have hexp : (0 : ℝ) < Real.exp (-(2 * ((m + i : ℕ) : ℝ) + 1 - n) / (2 * n)) :=
      Real.exp_pos _
    have h1 : (n.choose (m + (i + 1)) : ℝ) ≤
        ((n.choose m : ℝ) * Real.exp (-((i : ℝ) ^ 2) / (2 * n))) *
          Real.exp (-(2 * ((m + i : ℕ) : ℝ) + 1 - n) / (2 * n)) := by
      have h2 : m + (i + 1) = (m + i) + 1 := by omega
      rw [h2]
      exact hstep.trans (mul_le_mul_of_nonneg_right ih hexp.le)
    refine h1.trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hmR : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hm
    push_cast
    rw [← add_div, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith

/-- `List.count` as a sum of indicators. -/
lemma count_eq_sum_map (l : List DyckStep) (s : DyckStep) :
    l.count s = (l.map fun x => if x = s then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.count_cons, List.map_cons, List.sum_cons, ih]
    by_cases h : a = s <;> simp [h] <;> omega

/-- Prefix counts of `List.ofFn` as filter cardinalities. -/
lemma count_take_ofFn {m : ℕ} (g : Fin m → DyckStep) (s : DyckStep) (k : ℕ) :
    ((List.ofFn g).take k).count s
      = (univ.filter fun j : Fin m => (j : ℕ) < k ∧ g j = s).card := by
  rw [count_eq_sum_map, List.map_take, List.map_ofFn, List.sum_take_ofFn,
    Finset.card_filter, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by
    by_cases h1 : (j : ℕ) < k <;> by_cases h2 : g j = s <;>
      simp [h1, h2, Function.comp]

/-! ## Denominator: `centralBinom n ≤ (n+1) · card (DyckWordN n)` -/

/-- The list of a Dyck word of semilength `n` has length `2n`. -/
private lemma dyckWord_len {n : ℕ} (q : {p : DyckWord // p.semilength = n}) :
    2 * n = q.1.toList.length := by
  have h := q.1.two_mul_semilength_eq_length
  rw [q.2] at h
  exact h

/-- The step function of a mathlib Dyck word, reindexed over `Fin (2n)`. -/
private def dyckWordFun {n : ℕ} (q : {p : DyckWord // p.semilength = n}) :
    Fin (2 * n) → DyckStep :=
  fun i => q.1.toList.get (Fin.cast (dyckWord_len q) i)

private lemma ofFn_dyckWordFun {n : ℕ} (q : {p : DyckWord // p.semilength = n}) :
    List.ofFn (dyckWordFun q) = q.1.toList := by
  apply List.ext_getElem
  · rw [List.length_ofFn]; exact dyckWord_len q
  · intro i h1 h2
    rw [List.getElem_ofFn]
    simp [dyckWordFun, List.get_eq_getElem]

private lemma isDyck_dyckWordFun {n : ℕ} (q : {p : DyckWord // p.semilength = n}) :
    IsDyck n (fun i => decide (dyckWordFun q i = DyckStep.U)) := by
  have hcU : ∀ k, (q.1.toList.take k).count DyckStep.U
      = (univ.filter fun j : Fin (2 * n) =>
          (j : ℕ) < k ∧ dyckWordFun q j = DyckStep.U).card := by
    intro k; rw [← ofFn_dyckWordFun q, count_take_ofFn]
  have hcD : ∀ k, (q.1.toList.take k).count DyckStep.D
      = (univ.filter fun j : Fin (2 * n) =>
          (j : ℕ) < k ∧ dyckWordFun q j = DyckStep.D).card := by
    intro k; rw [← ofFn_dyckWordFun q, count_take_ofFn]
  have eU : ∀ k : ℕ, (univ.filter fun j : Fin (2 * n) =>
        (j : ℕ) < k ∧ (decide (dyckWordFun q j = DyckStep.U)) = true)
      = univ.filter fun j : Fin (2 * n) => (j : ℕ) < k ∧ dyckWordFun q j = DyckStep.U := by
    intro k
    apply Finset.filter_congr; intro j _; simp
  have eD : ∀ k : ℕ, (univ.filter fun j : Fin (2 * n) =>
        (j : ℕ) < k ∧ (decide (dyckWordFun q j = DyckStep.U)) = false)
      = univ.filter fun j : Fin (2 * n) => (j : ℕ) < k ∧ dyckWordFun q j = DyckStep.D := by
    intro k
    apply Finset.filter_congr; intro j _
    cases h : dyckWordFun q j <;> simp [h]
  constructor
  · intro k hk
    have hle := q.1.count_D_le_count_U k
    rw [hcU k, hcD k] at hle
    simp only [height]
    rw [eU k, eD k]
    omega
  · have heq := q.1.count_U_eq_count_D
    have htake : q.1.toList.take (2 * n) = q.1.toList :=
      List.take_of_length_le (le_of_eq (dyckWord_len q).symm)
    have h2 : (q.1.toList.take (2 * n)).count DyckStep.U
        = (q.1.toList.take (2 * n)).count DyckStep.D := by rw [htake]; exact heq
    rw [hcU (2 * n), hcD (2 * n)] at h2
    simp only [height]
    rw [eU (2 * n), eD (2 * n)]
    omega

/-- `catalan n` many Dyck words inject into our encoding. -/
lemma catalan_le_card_dyckWordN (n : ℕ) :
    catalan n ≤ Fintype.card (DyckWordN n) := by
  rw [← DyckWord.card_dyckWord_semilength_eq_catalan]
  apply Fintype.card_le_of_injective
    (fun q => (⟨fun i => decide (dyckWordFun q i = DyckStep.U),
      isDyck_dyckWordFun q⟩ : DyckWordN n))
  intro q1 q2 h
  have hw := congrArg Subtype.val h
  have hfun : dyckWordFun q1 = dyckWordFun q2 := by
    funext i
    have hi := congrFun hw i
    cases h1 : dyckWordFun q1 i <;> cases h2 : dyckWordFun q2 i <;>
      simp [h1, h2] at hi ⊢
  have hlist : q1.1.toList = q2.1.toList := by
    rw [← ofFn_dyckWordFun q1, ← ofFn_dyckWordFun q2, hfun]
  exact Subtype.ext (DyckWord.ext hlist)

/-- Denominator lower bound via Catalan's theorem. -/
lemma centralBinom_le_mul_card (n : ℕ) :
    n.centralBinom ≤ (n + 1) * Fintype.card (DyckWordN n) :=
  calc n.centralBinom = (n + 1) * catalan n := (succ_mul_catalan_eq_centralBinom n).symm
    _ ≤ (n + 1) * Fintype.card (DyckWordN n) :=
        Nat.mul_le_mul_left _ (catalan_le_card_dyckWordN n)

/-! ## Numerator: counting words by their first-half up-steps -/

/-- Midpoint height in terms of the first-half up-step count. -/
lemma height_mid_eq (n : ℕ) (w : Fin (2 * n) → Bool) :
    height n w n
      = 2 * ((univ.filter fun i : Fin (2 * n) =>
          (i : ℕ) < n ∧ w i = true).card : ℤ) - n := by
  have h := card_filter_lt_split (2 * n) n w
  simp only [height]
  omega

/-- Words with `n` up-steps in total, `s` of them in the first half, are
counted by choosing the up-step positions in each half independently. -/
lemma card_fixed_firstHalf_le (n s : ℕ) :
    (univ.filter fun w : Fin (2 * n) → Bool =>
        (univ.filter fun i : Fin (2 * n) => w i = true).card = n ∧
        (univ.filter fun i : Fin (2 * n) => (i : ℕ) < n ∧ w i = true).card = s).card
      ≤ n.choose s * n.choose (n - s) := by
  classical
  have hAcard : (univ.filter fun i : Fin (2 * n) => (i : ℕ) < n).card = n := by
    rw [card_filter_val_lt]; omega
  have hBcard : (univ.filter fun i : Fin (2 * n) => n ≤ (i : ℕ)).card = n := by
    have hpm := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin (2 * n)))) (fun i : Fin (2 * n) => (i : ℕ) < n)
    have hBeq : (univ.filter fun i : Fin (2 * n) => ¬ (i : ℕ) < n)
        = univ.filter fun i : Fin (2 * n) => n ≤ (i : ℕ) := by
      apply Finset.filter_congr
      intro i _
      simp [not_lt]
    rw [hBeq] at hpm
    have hu : (univ : Finset (Fin (2 * n))).card = 2 * n := by
      rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hbound : (((univ.filter fun i : Fin (2 * n) => (i : ℕ) < n).powersetCard s) ×ˢ
        ((univ.filter fun i : Fin (2 * n) => n ≤ (i : ℕ)).powersetCard (n - s))).card
      = n.choose s * n.choose (n - s) := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      hAcard, hBcard]
  rw [← hbound]
  apply Finset.card_le_card_of_injOn
    (fun w => (univ.filter fun i : Fin (2 * n) => (i : ℕ) < n ∧ w i = true,
               univ.filter fun i : Fin (2 * n) => n ≤ (i : ℕ) ∧ w i = true))
  · intro w hw
    rw [Finset.mem_coe, Finset.mem_filter] at hw
    obtain ⟨-, htot, hfst⟩ := hw
    have hsplit := card_filter_le_split (2 * n) n true w
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard,
      Finset.mem_powersetCard]
    refine ⟨⟨?_, hfst⟩, ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.1
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.1
    · show (univ.filter fun i : Fin (2 * n) => n ≤ (i : ℕ) ∧ w i = true).card = n - s
      omega
  · intro w1 h1 w2 h2 heq
    have e1 := congrArg Prod.fst heq
    have e2 := congrArg Prod.snd heq
    simp only at e1 e2
    funext i
    by_cases hi : (i : ℕ) < n
    · have hmem := Finset.ext_iff.mp e1 i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi] at hmem
      cases hw1 : w1 i <;> cases hw2 : w2 i <;> simp [hw1, hw2] at hmem ⊢
    · have hmem := Finset.ext_iff.mp e2 i
      rw [not_lt] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi] at hmem
      cases hw1 : w1 i <;> cases hw2 : w2 i <;> simp [hw1, hw2] at hmem ⊢

/-- Single-square tail bound: if `2 ≤ L ≤ 2s − n`, then
`(choose n s)² ≤ centralBinom n · exp(−L²/(16n))`. -/
lemma sq_choose_tail_bound (n s : ℕ) (L : ℝ) (hn : 1 ≤ n) (hs : s ≤ n)
    (hL2 : 2 ≤ L) (hsL : L ≤ 2 * (s : ℝ) - n) :
    ((n.choose s : ℝ)) ^ 2 ≤ (n.centralBinom : ℝ) * Real.exp (-(L ^ 2) / (16 * n)) := by
  have hm2 : n ≤ 2 * ((n + 1) / 2) := by omega
  have hm2' : 2 * ((n + 1) / 2) ≤ n + 1 := by omega
  have hns : n ≤ 2 * s := by
    have h : (n : ℝ) ≤ 2 * (s : ℝ) := by linarith
    exact_mod_cast h
  have hsm : (n + 1) / 2 ≤ s := by omega
  have hsi : s = (n + 1) / 2 + (s - (n + 1) / 2) := by omega
  have hgauss := choose_add_le_exp_mul n ((n + 1) / 2) hn hm2 (s - (n + 1) / 2)
  rw [← hsi] at hgauss
  -- from `L ≤ 2s − n ≤ 2i + 1` and `2 ≤ L`: first `1 ≤ i`, then `L ≤ 4i`
  have hiL : L ≤ 2 * ((s - (n + 1) / 2 : ℕ) : ℝ) + 1 := by
    have h1 : (s : ℝ) = ((n + 1) / 2 : ℕ) + ((s - (n + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast hsi
    have h2 : 2 * (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hm2'
    linarith
  have hi1 : 1 ≤ s - (n + 1) / 2 := by
    by_contra hcon
    have h0 : s - (n + 1) / 2 = 0 := by omega
    rw [h0] at hiL
    norm_num at hiL
    linarith
  have hLsq : L ^ 2 ≤ 16 * ((s - (n + 1) / 2 : ℕ) : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((s - (n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hi1
    nlinarith
  have hcb : ((n.choose ((n + 1) / 2) : ℝ)) ^ 2 ≤ (n.centralBinom : ℝ) := by
    exact_mod_cast sq_choose_le_centralBinom n ((n + 1) / 2) (by omega)
  have hsq : ((n.choose s : ℝ)) ^ 2
      ≤ ((n.choose ((n + 1) / 2) : ℝ)) ^ 2 *
        Real.exp (-(((s - (n + 1) / 2 : ℕ) : ℝ) ^ 2) / (2 * n)) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hgauss 2
    calc ((n.choose s : ℝ)) ^ 2 ≤ _ := h
      _ = _ := by ring
  have hexp2 : Real.exp (-(((s - (n + 1) / 2 : ℕ) : ℝ) ^ 2) / (2 * n)) ^ 2
      = Real.exp (-(((s - (n + 1) / 2 : ℕ) : ℝ) ^ 2) / n) := by
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [sq, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hmono : Real.exp (-(((s - (n + 1) / 2 : ℕ) : ℝ) ^ 2) / n)
      ≤ Real.exp (-(L ^ 2) / (16 * n)) := by
    apply Real.exp_le_exp.mpr
    have hkey : (-(L ^ 2) / (16 * (n : ℝ)))
        - (-(((s - (n + 1) / 2 : ℕ) : ℝ) ^ 2) / n)
        = (16 * ((s - (n + 1) / 2 : ℕ) : ℝ) ^ 2 - L ^ 2) / (16 * n) := by
      field_simp
      ring
    have h0 : (0 : ℝ) ≤ (16 * ((s - (n + 1) / 2 : ℕ) : ℝ) ^ 2 - L ^ 2) / (16 * n) :=
      div_nonneg (by linarith) (by positivity)
    linarith [hkey ▸ h0]
  calc ((n.choose s : ℝ)) ^ 2
      ≤ ((n.choose ((n + 1) / 2) : ℝ)) ^ 2 *
          Real.exp (-(((s - (n + 1) / 2 : ℕ) : ℝ) ^ 2) / n) := by
        rw [← hexp2]; exact hsq
    _ ≤ (n.centralBinom : ℝ) * Real.exp (-(L ^ 2) / (16 * n)) :=
        mul_le_mul hcb hmono (Real.exp_pos _).le (by positivity)

/-- Step 1: Dyck words in the tail event inject into balanced words whose
first half carries at least `(n+L)/2` up-steps. -/
lemma dyck_tail_le_words (n : ℕ) (L : ℝ) :
    (univ.filter fun x : DyckWordN n => L ≤ (height n x.1 n : ℝ)).card
      ≤ (univ.filter fun w : Fin (2 * n) → Bool =>
          (univ.filter fun i : Fin (2 * n) => w i = true).card = n ∧
          L ≤ 2 * ((univ.filter fun i : Fin (2 * n) =>
            (i : ℕ) < n ∧ w i = true).card : ℝ) - n).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun x => x.1)
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨card_true_of_isDyck x.1 x.2, ?_⟩
    have hcast := congrArg (fun z : ℤ => (z : ℝ)) (height_mid_eq n x.1)
    push_cast at hcast
    linarith [hx, hcast]
  · intro x hx y hy hxy
    exact Subtype.ext hxy


/-- Any set of balanced words in the tail event with a common first-half
count `s` obeys the single-square bound. -/
lemma fiber_bound (n s : ℕ) (L : ℝ) (hn : 1 ≤ n) (hL2 : 2 ≤ L) (hsn : s ≤ n)
    (F : Finset (Fin (2 * n) → Bool))
    (hF : ∀ w ∈ F, (univ.filter fun i : Fin (2 * n) => w i = true).card = n ∧
        L ≤ 2 * ((univ.filter fun i : Fin (2 * n) =>
          (i : ℕ) < n ∧ w i = true).card : ℝ) - n ∧
        (univ.filter fun i : Fin (2 * n) => (i : ℕ) < n ∧ w i = true).card = s) :
    ((F.card : ℝ)) ≤ (n.centralBinom : ℝ) * Real.exp (-(L ^ 2) / (16 * n)) := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨w0, hw0⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  · obtain ⟨htot0, hL0, hs0⟩ := hF w0 hw0
    rw [hs0] at hL0
    have hsub : F ⊆ univ.filter fun w : Fin (2 * n) → Bool =>
        (univ.filter fun i : Fin (2 * n) => w i = true).card = n ∧
        (univ.filter fun i : Fin (2 * n) => (i : ℕ) < n ∧ w i = true).card = s := by
      intro w hw
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hF w hw).1, (hF w hw).2.2⟩
    have hcount := (Finset.card_le_card hsub).trans (card_fixed_firstHalf_le n s)
    rw [Nat.choose_symm hsn] at hcount
    have hcountR : ((F.card : ℝ)) ≤ ((n.choose s : ℝ)) ^ 2 := by
      rw [sq]
      exact_mod_cast hcount
    exact hcountR.trans (sq_choose_tail_bound n s L hn hsn hL2 hL0)

/-- Step 2: the balanced-word tail count is at most
`(n+1) · centralBinom n · exp(−L²/(16n))`, for `2 ≤ L`. -/
lemma words_tail_bound (n : ℕ) (L : ℝ) (hn : 1 ≤ n) (hL2 : 2 ≤ L) :
    (((univ.filter fun w : Fin (2 * n) → Bool =>
        (univ.filter fun i : Fin (2 * n) => w i = true).card = n ∧
        L ≤ 2 * ((univ.filter fun i : Fin (2 * n) =>
          (i : ℕ) < n ∧ w i = true).card : ℝ) - n).card : ℝ))
      ≤ (n + 1) * ((n.centralBinom : ℝ) * Real.exp (-(L ^ 2) / (16 * n))) := by
  classical
  have hmaps : ∀ w ∈ (univ.filter fun w : Fin (2 * n) → Bool =>
      (univ.filter fun i : Fin (2 * n) => w i = true).card = n ∧
      L ≤ 2 * ((univ.filter fun i : Fin (2 * n) =>
        (i : ℕ) < n ∧ w i = true).card : ℝ) - n),
      (univ.filter fun i : Fin (2 * n) => (i : ℕ) < n ∧ w i = true).card
        ∈ Finset.range (n + 1) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hsub : (univ.filter fun i : Fin (2 * n) => (i : ℕ) < n ∧ w i = true)
        ⊆ univ.filter fun i : Fin (2 * n) => w i = true := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.2
    have hcard := Finset.card_le_card hsub
    rw [Finset.mem_range]
    omega
  have hfiber := Finset.card_eq_sum_card_fiberwise hmaps
  have hsumle : (((univ.filter fun w : Fin (2 * n) → Bool =>
      (univ.filter fun i : Fin (2 * n) => w i = true).card = n ∧
      L ≤ 2 * ((univ.filter fun i : Fin (2 * n) =>
        (i : ℕ) < n ∧ w i = true).card : ℝ) - n).card : ℝ))
      ≤ ∑ _s ∈ Finset.range (n + 1),
          ((n.centralBinom : ℝ) * Real.exp (-(L ^ 2) / (16 * n))) := by
    rw [hfiber]
    push_cast
    apply Finset.sum_le_sum
    intro s hs
    apply fiber_bound n s L hn hL2 (by rw [Finset.mem_range] at hs; omega)
    intro w hw
    rw [Finset.mem_filter] at hw
    obtain ⟨hwW, hws⟩ := hw
    rw [Finset.mem_filter] at hwW
    exact ⟨hwW.2.1, hwW.2.2, hws⟩
  refine hsumle.trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  exact le_rfl

/-- Main helper: stationary midpoint tail bound, stated via `height`
(`midHeight` is defined downstream in `Setup/Toolkit.lean`). -/
theorem stationary_height_tail (n : ℕ) (L : ℝ) (hL : 0 ≤ L) (hn : 1 ≤ n) :
    ((univ.filter fun x : DyckWordN n => L ≤ (height n x.1 n : ℝ)).card : ℝ) /
        Fintype.card (DyckWordN n) ≤
      ((n : ℝ) + 1) ^ 2 * Real.exp (-(L ^ 2) / (16 * n)) := by
  have hcardpos : 0 < Fintype.card (DyckWordN n) :=
    Fintype.card_pos_iff.mpr ⟨⟨fun i => decide ((i : ℕ) < n), mountain_isDyck n⟩⟩
  have hcardposR : (0 : ℝ) < (Fintype.card (DyckWordN n) : ℝ) := by
    exact_mod_cast hcardpos
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rcases le_total L 2 with hL2 | hL2
  · -- trivial regime: the probability is at most `1`, the bound exceeds `1`
    have hLHS : ((univ.filter fun x : DyckWordN n =>
        L ≤ (height n x.1 n : ℝ)).card : ℝ) / Fintype.card (DyckWordN n) ≤ 1 := by
      rw [div_le_one hcardposR]
      have h := Finset.card_filter_le (univ : Finset (DyckWordN n))
        (fun x => L ≤ (height n x.1 n : ℝ))
      have h2 : (univ : Finset (DyckWordN n)).card = Fintype.card (DyckWordN n) :=
        Finset.card_univ
      exact_mod_cast le_trans h (le_of_eq h2)
    refine hLHS.trans ?_
    have hexp : Real.exp (-(1 : ℝ) / 4) ≤ Real.exp (-(L ^ 2) / (16 * n)) := by
      apply Real.exp_le_exp.mpr
      have hkey : (-(L ^ 2) / (16 * (n : ℝ))) - (-(1 : ℝ) / 4)
          = (4 * n - L ^ 2) / (16 * n) := by
        field_simp
        ring
      have h0 : (0 : ℝ) ≤ (4 * (n : ℝ) - L ^ 2) / (16 * n) :=
        div_nonneg (by nlinarith) (by positivity)
      linarith [hkey ▸ h0]
    have hexp34 : (3 : ℝ) / 4 ≤ Real.exp (-(1 : ℝ) / 4) := by
      have := Real.add_one_le_exp (-(1 : ℝ) / 4)
      linarith
    have h4 : (4 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    calc (1 : ℝ) ≤ 4 * (3 / 4) := by norm_num
      _ ≤ ((n : ℝ) + 1) ^ 2 * Real.exp (-(L ^ 2) / (16 * n)) :=
          mul_le_mul h4 (le_trans hexp34 hexp) (by norm_num) (by positivity)
  · -- main regime `2 ≤ L`
    rw [div_le_iff₀ hcardposR]
    have haR : ((univ.filter fun x : DyckWordN n =>
        L ≤ (height n x.1 n : ℝ)).card : ℝ)
        ≤ (((univ.filter fun w : Fin (2 * n) → Bool =>
            (univ.filter fun i : Fin (2 * n) => w i = true).card = n ∧
            L ≤ 2 * ((univ.filter fun i : Fin (2 * n) =>
              (i : ℕ) < n ∧ w i = true).card : ℝ) - n).card : ℝ)) := by
      exact_mod_cast dyck_tail_le_words n L
    have h1 := haR.trans (words_tail_bound n L hn hL2)
    refine h1.trans ?_
    have hden : (n.centralBinom : ℝ) ≤ ((n : ℝ) + 1) * Fintype.card (DyckWordN n) := by
      exact_mod_cast centralBinom_le_mul_card n
    have hexppos : (0 : ℝ) < Real.exp (-(L ^ 2) / (16 * n)) := Real.exp_pos _
    calc ((n : ℝ) + 1) * ((n.centralBinom : ℝ) * Real.exp (-(L ^ 2) / (16 * n)))
        ≤ ((n : ℝ) + 1) * ((((n : ℝ) + 1) * Fintype.card (DyckWordN n)) *
            Real.exp (-(L ^ 2) / (16 * n))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hden hexppos.le) (by positivity)
      _ = ((n : ℝ) + 1) ^ 2 * Real.exp (-(L ^ 2) / (16 * n)) *
            Fintype.card (DyckWordN n) := by ring

end DyckCert
