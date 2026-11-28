/-
Paper Lemma `lem:statheight` with the paper's exact constants:
`π(H ≥ L) ≤ (n+1)·e^{−L²/(2n)}` for every `L ≥ 0`.

Route (the paper's): the midpoint height is `H = 2S − n`, `S` the number of
up-steps in the first half.  Among balanced words, `S = s` for at most
`C(n,s)·C(n,n−s)` words (`card_fixed_firstHalf_le`).  Hoeffding for the
hypergeometric is proved by Chernoff, with the hypergeometric moment
generating function dominated by the binomial one:
`Σ_s C(n,s)C(n,n−s)(1+y)^s = Σ_k C(n,k)C(2n−k,n) y^k ≤ C(2n,n)(1+y/2)^n`
for `y ≥ 0`, because `2^k·C(2n−k,n) ≤ C(2n,n)`; then
`cosh u ≤ e^{u²/2}` with `λ = 2L/n`.  Finally `C(2n,n) ≤ (n+1)·|D_n|`.
-/
import Dyckcert.LowerBound.StationaryTail
import Dyckcert.Setup.Toolkit
namespace DyckCert

open Finset

namespace StatHeightExact

/-- `Σ_s C(n,s)·C(n,n−s)·C(s,k) = C(n,k)·C(2n−k,n)` for `k ≤ n`. -/
lemma sum_choose_mul_choose (n k : ℕ) (hk : k ≤ n) :
    ∑ s ∈ range (n + 1), n.choose s * n.choose (n - s) * s.choose k
      = n.choose k * (2 * n - k).choose n := by
  have hsplit : n + 1 = k + (n - k + 1) := by omega
  rw [hsplit, Finset.sum_range_add]
  have h0 : ∑ s ∈ range k, n.choose s * n.choose (n - s) * s.choose k = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    rw [Finset.mem_range] at hs
    rw [Nat.choose_eq_zero_of_lt hs, mul_zero]
  rw [h0, zero_add]
  have hterm : ∀ j ∈ range (n - k + 1),
      n.choose (k + j) * n.choose (n - (k + j)) * (k + j).choose k
        = n.choose k * ((n - k).choose j * n.choose (n - k - j)) := by
    intro j _
    have hcm := Nat.choose_mul (n := n) (k := k + j) (s := k) (by omega)
    have e1 : k + j - k = j := by omega
    have e2 : n - (k + j) = n - k - j := by omega
    rw [e1] at hcm
    rw [e2]
    calc n.choose (k + j) * n.choose (n - k - j) * (k + j).choose k
        = (n.choose (k + j) * (k + j).choose k) * n.choose (n - k - j) := by ring
      _ = (n.choose k * (n - k).choose j) * n.choose (n - k - j) := by rw [hcm]
      _ = _ := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have hv := Nat.add_choose_eq (n - k) n (n - k)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
  have e3 : n - k + n = 2 * n - k := by omega
  rw [e3] at hv
  rw [← hv]
  have e4 : 2 * n - k = (n - k) + n := by omega
  rw [e4, Nat.choose_symm_add]

/-- `2·C(m,n) ≤ C(m+1,n)` when `m < 2n`. -/
lemma two_mul_choose_le_succ (m n : ℕ) (hm : m < 2 * n) :
    2 * m.choose n ≤ (m + 1).choose n := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [Nat.choose_succ_succ']
  have hr := Nat.choose_succ_right_eq m j
  -- `C(m,j+1)(j+1) = C(m,j)(m−j)` and `m − j ≤ j + 1`
  have hle : m.choose (j + 1) ≤ m.choose j := by
    have hmj : m - j ≤ j + 1 := by omega
    have : m.choose (j + 1) * (j + 1) ≤ m.choose j * (j + 1) := by
      rw [hr]; exact Nat.mul_le_mul_left _ hmj
    exact Nat.le_of_mul_le_mul_right this (by omega)
  omega

/-- `2^k·C(2n−k,n) ≤ C(2n,n)` for `k ≤ n`. -/
lemma two_pow_mul_choose_le (n k : ℕ) (hk : k ≤ n) :
    2 ^ k * (2 * n - k).choose n ≤ (2 * n).choose n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (by omega)
    have hstep := two_mul_choose_le_succ (2 * n - (k + 1)) n (by omega)
    have e : 2 * n - (k + 1) + 1 = 2 * n - k := by omega
    rw [e] at hstep
    calc 2 ^ (k + 1) * (2 * n - (k + 1)).choose n
        = 2 ^ k * (2 * (2 * n - (k + 1)).choose n) := by ring
      _ ≤ 2 ^ k * (2 * n - k).choose n := Nat.mul_le_mul_left _ hstep
      _ ≤ _ := ih'

/-- Binomial expansion padded to `range (n+1)`: `(1+y)^s = Σ_{k≤n} C(s,k) y^k`
for `s ≤ n`. -/
lemma one_add_pow_eq_sum (s n : ℕ) (hs : s ≤ n) (y : ℝ) :
    (1 + y) ^ s = ∑ k ∈ range (n + 1), (s.choose k : ℝ) * y ^ k := by
  rw [add_comm, add_pow]
  have hsub : range (s + 1) ⊆ range (n + 1) := by
    intro k hk; rw [Finset.mem_range] at hk ⊢; omega
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro k _
    rw [one_pow, mul_one, mul_comm]
  · intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- **Hypergeometric MGF ≤ binomial MGF** (for nonnegative tilts):
`Σ_s C(n,s)·C(n,n−s)·(1+y)^s ≤ C(2n,n)·(1+y/2)^n` for `y ≥ 0`. -/
lemma hyp_mgf_le (n : ℕ) (y : ℝ) (hy : 0 ≤ y) :
    ∑ s ∈ range (n + 1), ((n.choose s : ℝ) * (n.choose (n - s) : ℝ)) * (1 + y) ^ s
      ≤ ((2 * n).choose n : ℝ) * (1 + y / 2) ^ n := by
  have hexp : ∀ s ∈ range (n + 1),
      ((n.choose s : ℝ) * (n.choose (n - s) : ℝ)) * (1 + y) ^ s
        = ∑ k ∈ range (n + 1),
            ((n.choose s : ℝ) * (n.choose (n - s) : ℝ) * (s.choose k : ℝ)) * y ^ k := by
    intro s hs
    rw [Finset.mem_range] at hs
    rw [one_add_pow_eq_sum s n (by omega) y, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _; ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  have hinner : ∀ k ∈ range (n + 1),
      ∑ s ∈ range (n + 1),
          ((n.choose s : ℝ) * (n.choose (n - s) : ℝ) * (s.choose k : ℝ)) * y ^ k
        = ((n.choose k : ℝ) * ((2 * n - k).choose n : ℝ)) * y ^ k := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← Finset.sum_mul]
    congr 1
    have h := sum_choose_mul_choose n k (by omega)
    exact_mod_cast h
  rw [Finset.sum_congr rfl hinner]
  have hbin : (1 + y / 2) ^ n
      = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (y / 2) ^ k := one_add_pow_eq_sum n n le_rfl _
  rw [hbin, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  rw [Finset.mem_range] at hk
  have h2 : ((2 : ℝ) ^ k * ((2 * n - k).choose n : ℝ)) ≤ ((2 * n).choose n : ℝ) := by
    exact_mod_cast two_pow_mul_choose_le n k (by omega)
  have hyk : y ^ k = 2 ^ k * (y / 2) ^ k := by
    rw [← mul_pow]; congr 1; ring
  have hnn : 0 ≤ (n.choose k : ℝ) * (y / 2) ^ k := by positivity
  rw [hyk]
  calc (n.choose k : ℝ) * ((2 * n - k).choose n : ℝ) * (2 ^ k * (y / 2) ^ k)
      = (2 ^ k * ((2 * n - k).choose n : ℝ)) * ((n.choose k : ℝ) * (y / 2) ^ k) := by ring
    _ ≤ ((2 * n).choose n : ℝ) * ((n.choose k : ℝ) * (y / 2) ^ k) :=
        mul_le_mul_of_nonneg_right h2 hnn

/-- `(1 + (e^{2u} − 1)/2)^n ≤ e^{nu + nu²/2}` (via `cosh u ≤ e^{u²/2}`). -/
lemma tilt_pow_le (n : ℕ) (u : ℝ) :
    (1 + (Real.exp (2 * u) - 1) / 2) ^ n
      ≤ Real.exp ((n : ℝ) * u + (n : ℝ) * (u ^ 2 / 2)) := by
  have hEF : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have hEE : Real.exp (2 * u) = Real.exp u * Real.exp u := by
    rw [← Real.exp_add]; ring_nf
  have hc : 1 + (Real.exp (2 * u) - 1) / 2 = Real.exp u * Real.cosh u := by
    rw [Real.cosh_eq, hEE]
    linear_combination (-1 / 2 : ℝ) * hEF
  rw [hc, mul_pow, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (Real.cosh_pos u).le (Real.cosh_le_exp_half_sq u) n

/-- **Hoeffding for the hypergeometric** (paper, proof of `lem:statheight`):
`Σ_{s : 2s−n ≥ L} C(n,s)·C(n,n−s) ≤ C(2n,n)·e^{−L²/(2n)}` for `L ≥ 0`. -/
lemma hyp_tail_le (n : ℕ) (hn : 1 ≤ n) (L : ℝ) (hL : 0 ≤ L) :
    ∑ s ∈ (range (n + 1)).filter (fun s : ℕ => L ≤ 2 * (s : ℝ) - n),
        ((n.choose s : ℝ) * (n.choose (n - s) : ℝ))
      ≤ ((2 * n).choose n : ℝ) * Real.exp (-(L ^ 2) / (2 * n)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set u : ℝ := L / n with hu
  have hu0 : 0 ≤ u := div_nonneg hL hnR.le
  have hy : 0 ≤ Real.exp (2 * u) - 1 := by
    linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * u)]
  have hmgf := hyp_mgf_le n (Real.exp (2 * u) - 1) hy
  have e1 : 1 + (Real.exp (2 * u) - 1) = Real.exp (2 * u) := by ring
  rw [e1] at hmgf
  set T := ∑ s ∈ (range (n + 1)).filter (fun s : ℕ => L ≤ 2 * (s : ℝ) - n),
        ((n.choose s : ℝ) * (n.choose (n - s) : ℝ)) with hT
  have hstep : T * Real.exp (u * (n + L))
      ≤ ∑ s ∈ range (n + 1),
          ((n.choose s : ℝ) * (n.choose (n - s) : ℝ)) * Real.exp (2 * u) ^ s := by
    rw [hT, Finset.sum_mul]
    calc ∑ s ∈ (range (n + 1)).filter (fun s : ℕ => L ≤ 2 * (s : ℝ) - n),
          ((n.choose s : ℝ) * (n.choose (n - s) : ℝ)) * Real.exp (u * (n + L))
        ≤ ∑ s ∈ (range (n + 1)).filter (fun s : ℕ => L ≤ 2 * (s : ℝ) - n),
          ((n.choose s : ℝ) * (n.choose (n - s) : ℝ)) * Real.exp (2 * u) ^ s := by
          apply Finset.sum_le_sum
          intro s hs
          rw [Finset.mem_filter] at hs
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← Real.exp_nat_mul]
          apply Real.exp_le_exp.mpr
          nlinarith [hs.2]
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro s _ _
          positivity
  have hbound : T * Real.exp (u * (n + L))
      ≤ ((2 * n).choose n : ℝ) * Real.exp ((n : ℝ) * u + (n : ℝ) * (u ^ 2 / 2)) :=
    hstep.trans (hmgf.trans
      (mul_le_mul_of_nonneg_left (tilt_pow_le n u) (by positivity)))
  have hexp_eq : (n : ℝ) * u + (n : ℝ) * (u ^ 2 / 2) - u * (n + L)
      = -(L ^ 2) / (2 * n) := by
    rw [hu]; field_simp; ring
  have hEpos : 0 < Real.exp (u * (n + L)) := Real.exp_pos _
  calc T = (T * Real.exp (u * (n + L))) * Real.exp (-(u * (n + L))) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ (((2 * n).choose n : ℝ) * Real.exp ((n : ℝ) * u + (n : ℝ) * (u ^ 2 / 2)))
          * Real.exp (-(u * (n + L))) :=
        mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
    _ = ((2 * n).choose n : ℝ) * Real.exp (-(L ^ 2) / (2 * n)) := by
        rw [mul_assoc, ← Real.exp_add, ← hexp_eq]; ring_nf

/-- Balanced words whose first half carries `S` up-steps with `2S − n ≥ L`
number at most `Σ_{s : 2s−n ≥ L} C(n,s)·C(n,n−s)`. -/
lemma words_tail_le_sum (n : ℕ) (L : ℝ) :
    (((univ.filter fun w : Fin (2 * n) → Bool =>
        (univ.filter fun i : Fin (2 * n) => w i = true).card = n ∧
        L ≤ 2 * ((univ.filter fun i : Fin (2 * n) =>
          (i : ℕ) < n ∧ w i = true).card : ℝ) - n).card : ℝ))
      ≤ ∑ s ∈ (range (n + 1)).filter (fun s : ℕ => L ≤ 2 * (s : ℝ) - n),
          ((n.choose s : ℝ) * (n.choose (n - s) : ℝ)) := by
  classical
  set W := univ.filter fun w : Fin (2 * n) → Bool =>
      (univ.filter fun i : Fin (2 * n) => w i = true).card = n ∧
      L ≤ 2 * ((univ.filter fun i : Fin (2 * n) =>
        (i : ℕ) < n ∧ w i = true).card : ℝ) - n with hW
  set S : (Fin (2 * n) → Bool) → ℕ := fun w =>
      (univ.filter fun i : Fin (2 * n) => (i : ℕ) < n ∧ w i = true).card with hS
  have hmaps : ∀ w ∈ W, S w ∈ (range (n + 1)).filter (fun s : ℕ => L ≤ 2 * (s : ℝ) - n) := by
    intro w hw
    rw [hW, Finset.mem_filter] at hw
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hw.2.2⟩
    have hsub : (univ.filter fun i : Fin (2 * n) => (i : ℕ) < n ∧ w i = true)
        ⊆ univ.filter fun i : Fin (2 * n) => w i = true := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.2
    have hcard := Finset.card_le_card hsub
    have := hw.2.1
    simp only [hS]
    omega
  have hfiber := Finset.card_eq_sum_card_fiberwise (f := S) (t := (range (n + 1)).filter
    (fun s : ℕ => L ≤ 2 * (s : ℝ) - n)) (fun w hw => hmaps w hw)
  rw [hfiber]
  push_cast
  apply Finset.sum_le_sum
  intro s _
  have hsub : W.filter (fun w => S w = s) ⊆ univ.filter fun w : Fin (2 * n) → Bool =>
      (univ.filter fun i : Fin (2 * n) => w i = true).card = n ∧
      (univ.filter fun i : Fin (2 * n) => (i : ℕ) < n ∧ w i = true).card = s := by
    intro w hw
    rw [Finset.mem_filter, hW, Finset.mem_filter] at hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hw.1.2.1, hw.2⟩
  have h1 := (Finset.card_le_card hsub).trans (card_fixed_firstHalf_le n s)
  exact_mod_cast h1

end StatHeightExact

open StatHeightExact in
/-- **Paper Lemma `lem:statheight`** (stationary midpoint height), with the
paper's constants: for every `L ≥ 0`, `π(H ≥ L) ≤ (n+1)·e^{−L²/(2n)}`, where
`H = height n x n` and `π` is uniform on `D_n`.  (For `n = 0` Lean's
`x / 0 = 0` makes the right side `1`, so no hypothesis on `n` is needed.) -/
theorem stationary_height_tail_exact (n : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ((univ.filter fun x : DyckWordN n => L ≤ (height n x.1 n : ℝ)).card : ℝ) /
        Fintype.card (DyckWordN n) ≤
      ((n : ℝ) + 1) * Real.exp (-(L ^ 2) / (2 * n)) := by
  have hcardpos : 0 < Fintype.card (DyckWordN n) :=
    Fintype.card_pos_iff.mpr ⟨⟨fun i => decide ((i : ℕ) < n), mountain_isDyck n⟩⟩
  have hcardposR : (0 : ℝ) < (Fintype.card (DyckWordN n) : ℝ) := by
    exact_mod_cast hcardpos
  have hLHS1 : ((univ.filter fun x : DyckWordN n =>
      L ≤ (height n x.1 n : ℝ)).card : ℝ) ≤ Fintype.card (DyckWordN n) := by
    have h := Finset.card_filter_le (univ : Finset (DyckWordN n))
      (fun x => L ≤ (height n x.1 n : ℝ))
    rw [Finset.card_univ] at h
    exact_mod_cast h
  rcases Nat.eq_zero_or_pos n with hn0 | hn1
  · subst hn0
    rw [div_le_iff₀ hcardposR]
    simpa using hLHS1
  have hnum := dyck_tail_le_words n L
  have hnumR : ((univ.filter fun x : DyckWordN n => L ≤ (height n x.1 n : ℝ)).card : ℝ)
      ≤ (((univ.filter fun w : Fin (2 * n) → Bool =>
        (univ.filter fun i : Fin (2 * n) => w i = true).card = n ∧
        L ≤ 2 * ((univ.filter fun i : Fin (2 * n) =>
          (i : ℕ) < n ∧ w i = true).card : ℝ) - n).card : ℝ)) := by
    exact_mod_cast hnum
  have htail := (hnumR.trans (words_tail_le_sum n L)).trans (hyp_tail_le n hn1 L hL)
  have hden : ((2 * n).choose n : ℝ) ≤ ((n : ℝ) + 1) * Fintype.card (DyckWordN n) := by
    have h := centralBinom_le_mul_card n
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    exact_mod_cast h
  rw [div_le_iff₀ hcardposR]
  calc ((univ.filter fun x : DyckWordN n => L ≤ (height n x.1 n : ℝ)).card : ℝ)
      ≤ ((2 * n).choose n : ℝ) * Real.exp (-(L ^ 2) / (2 * n)) := htail
    _ ≤ (((n : ℝ) + 1) * Fintype.card (DyckWordN n)) * Real.exp (-(L ^ 2) / (2 * n)) :=
        mul_le_mul_of_nonneg_right hden (Real.exp_pos _).le
    _ = ((n : ℝ) + 1) * Real.exp (-(L ^ 2) / (2 * n)) * Fintype.card (DyckWordN n) := by
        ring

/-- `lem:statheight` in the `midHeight` form of `stationary_midHeight_tail`
(Setup/Toolkit.lean), with the paper's bound `(n+1)·e^{−L²/(2n)}`. -/
theorem stationary_midHeight_tail_exact (n : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ((univ.filter fun x => L ≤ (midHeight n x : ℝ)).card : ℝ) /
        Fintype.card (DyckWordN n) ≤
      ((n : ℝ) + 1) * Real.exp (-(L ^ 2) / (2 * n)) := by
  simpa only [midHeight] using stationary_height_tail_exact n L hL

end DyckCert
