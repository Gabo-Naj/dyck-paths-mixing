/-
The explicit up-step probability (paper: "Dividing the count
after an up-step by the current count gives up-step probability `((h+2)/(h+1)) · k/r`"),
from the ballot numbers of `Bridge`.
-/
import Dyckcert.SpectralGap.GapTwelve.Kernel
namespace DyckCert
namespace GapTwelve

open Finset Bridge

variable {n : ℕ}

/-- The ballot ratio, in the form `B_{k}(h+1) (h+1) r = B_{k+1}(h) (h+2) (k+1)` with
`r = 2k + h + 2` steps left. -/
lemma ballot_ratio (k e : ℕ) :
    (ballot k (e + 1) : ℝ) * ((e : ℝ) + 1) * (2 * (k : ℝ) + e + 2)
      = (ballot (k + 1) e : ℝ) * ((e : ℝ) + 2) * ((k : ℝ) + 1) := by
  have e1 := ballot_closed k (e + 1)
  have e2 := ballot_closed (k + 1) e
  have e3 := Nat.add_one_mul_choose_eq (2 * k + e + 1) k
  rw [show 2 * k + (e + 1) = 2 * k + e + 1 by ring] at e1
  rw [show 2 * (k + 1) + e = 2 * k + e + 1 + 1 by ring] at e2
  have r1 := congrArg (Nat.cast : ℕ → ℝ) e1
  have r2 := congrArg (Nat.cast : ℕ → ℝ) e2
  have r3 := congrArg (Nat.cast : ℕ → ℝ) e3
  push_cast at r1 r2 r3
  have hQ : (k : ℝ) + e + 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ hQ
  linear_combination ((e : ℝ) + 1) * (2 * k + e + 2) * r1 + ((e : ℝ) + 1) * (e + 2) * r3
    - ((e : ℝ) + 2) * (k + 1) * r2

/-- A Dyck word has at most `n` up-steps in any prefix. -/
lemma count_true_take_le (w : DyckWordN n) (L : ℕ) :
    ((List.ofFn w.1).take L).count true ≤ n := by
  have h := ((isDyck_iff n w.1).mp w.2).1
  calc ((List.ofFn w.1).take L).count true ≤ (List.ofFn w.1).count true :=
        (List.take_sublist L _).count_le true
    _ = n := h

/-- Membership in the prefix class of `P ++ [true]`. -/
lemma take_succ_eq_iff (i : ℕ) (hi : i < 2 * n) (w : DyckWordN n) (P : List Bool)
    (hP : P.length = i) :
    (List.ofFn w.1).take (i + 1) = P ++ [true]
      ↔ (List.ofFn w.1).take i = P ∧ hgt n (i + 1) w = hgt n i w + 1 := by
  have hlen : i < (List.ofFn w.1).length := by rw [List.length_ofFn]; exact hi
  rw [List.take_succ_eq_append_getElem hlen, List.getElem_ofFn]
  have hstep : hgt n (i + 1) w = hgt n i w + 1 ↔ w.1 ⟨i, hi⟩ = true := by
    unfold hgt
    rw [height_succ n w.1 i hi]
    cases w.1 ⟨i, hi⟩ <;> simp
  rw [hstep]
  constructor
  · intro h
    have := List.append_inj h (by rw [List.length_take, List.length_ofFn, hP]; omega)
    refine ⟨this.1, ?_⟩
    simpa using this.2
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

/-- The conditional average of the up-step indicator is `pUp`. -/
lemma condAvg_up (i : ℕ) (w : DyckWordN n) :
    condAvg n (hgt n i)
        (fun z => if hgt n (i + 1) z = hgt n i z + 1 then (1 : ℝ) else 0) w
      = pUp n i (hgt n i w) := by
  unfold condAvg avgOn pUp
  rw [Finset.sum_boole, Finset.filter_filter]
  congr 3
  ext z
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2, h1]⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2, h1]⟩

/-- **The up-step probability** (paper: `P(up | H_i = h) = ((h+2)/(h+1)) · k/r` with
`r = 2n − i` steps and `k = (r−h)/2` up-steps left), in the form
`pUp · 2r(h+1) = (h+2)(r−h)`. -/
theorem pUp_formula (i : ℕ) (hi : i < 2 * n) (x : DyckWordN n) :
    pUp n i (hgt n i x) * (2 * ((2 * n - i : ℕ) : ℝ) * ((hgt n i x : ℝ) + 1))
      = ((hgt n i x : ℝ) + 2) * (((2 * n - i : ℕ) : ℝ) - hgt n i x) := by
  set P := (List.ofFn x.1).take i with hPdef
  have hPlen : P.length = i := by rw [hPdef, List.length_take, List.length_ofFn]; omega
  have hPnn : nonNegFrom 0 P = true := by
    have hfull := ((isDyck_iff n x.1).mp x.2).2
    rw [← List.take_append_drop i (List.ofFn x.1), nonNegFrom_append] at hfull
    exact hfull.1
  set u := P.count true with hu
  set d := P.count false with hd
  have hud : u + d = i := by rw [hu, hd, count_true_add_count_false, hPlen]
  have he := endHeight_add_count P 0 hPnn
  set e := endHeight 0 P with heDef
  have hun : u ≤ n := count_true_take_le x i
  have hh : hgt n i x = (e : ℤ) := by
    unfold hgt
    rw [height_eq_counts, ← hPdef, ← hu, ← hd]
    omega
  set A := univ.filter fun w : DyckWordN n => (List.ofFn w.1).take P.length = P with hA
  have hAcard : A.card = ballot (n - u) e := card_dyckWordN_prefix n P hPnn hun (by omega)
  have hmemA : ∀ w : DyckWordN n, w ∈ A ↔ ∀ j : Fin (2 * n), (j : ℕ) < i → w.1 j = x.1 j := by
    intro w
    rw [hA, mem_filter, hPlen, hPdef, Marginals.take_ofFn_eq_iff n i w.1 x.1 hi.le]
    simp
  have hW : DependsBelow i (fun w : DyckWordN n => if w ∈ A then (1 : ℝ) else 0) := by
    intro y z hyz
    have : y ∈ A ↔ z ∈ A := by
      rw [hmemA, hmemA]
      constructor
      · intro h j hj; rw [← hyz j hj]; exact h j hj
      · intro h j hj; rw [hyz j hj]; exact h j hj
    simp only [this]
  have hZ : DependsAbove i
      (fun w : DyckWordN n => if hgt n (i + 1) w = hgt n i w + 1 then (1 : ℝ) else 0) := by
    intro y z hyz hab
    have : hgt n (i + 1) y = hgt n (i + 1) z := by
      unfold hgt at hyz ⊢
      exact height_congr_above (Nat.le_succ i) hyz hab
    simp only [this, hyz]
  have hcut := markov_cut i _ _ hW hZ
  simp only [condAvg_up, ite_mul, one_mul, zero_mul] at hcut
  rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.sum_boole] at hcut
  simp only [Finset.univ_inter] at hcut
  have hpA : ∀ w ∈ A, pUp n i (hgt n i w) = pUp n i (hgt n i x) := by
    intro w hw
    rw [hmemA] at hw
    congr 1
    unfold hgt
    exact height_congr_below le_rfl hw
  rw [Finset.sum_congr rfl hpA, Finset.sum_const, nsmul_eq_mul, hA,
    Finset.filter_filter, ← hA] at hcut
  have hBpos : (0 : ℝ) < (ballot (n - u) e : ℝ) := by exact_mod_cast Correlation.ballot_pos _ _
  rw [hAcard] at hcut
  have hcastH : (hgt n i x : ℝ) = (e : ℝ) := by rw [hh]; simp
  rw [hcastH]
  rcases Nat.lt_or_ge u n with hlt | hge
  · -- an up-step is still available
    set k := n - u - 1 with hk
    have hnu : n - u = k + 1 := by omega
    have hr : 2 * n - i = 2 * k + e + 2 := by omega
    set P' := P ++ [true] with hP'
    have hP'nn : nonNegFrom 0 P' = true := by
      rw [hP', nonNegFrom_append]; exact ⟨hPnn, by simp⟩
    have hP'u : P'.count true = u + 1 := by rw [hP', List.count_append]; simp [hu]
    have hP'd : P'.count false = d := by rw [hP', List.count_append]; simp [hd]
    have hP'e : endHeight 0 P' = e + 1 := by
      have := endHeight_add_count P' 0 hP'nn
      rw [hP'u, hP'd] at this
      omega
    have hA'card := card_dyckWordN_prefix n P' hP'nn (by omega) (by omega)
    rw [hP'u, hP'e, show n - (u + 1) = k by omega] at hA'card
    have hfil : (univ.filter fun w : DyckWordN n =>
        (List.ofFn w.1).take P.length = P ∧ hgt n (i + 1) w = hgt n i w + 1)
        = univ.filter fun w : DyckWordN n => (List.ofFn w.1).take P'.length = P' := by
      apply Finset.filter_congr
      intro w _
      rw [show P'.length = i + 1 by rw [hP']; simp [hPlen], hPlen,
        take_succ_eq_iff i hi w P hPlen]
    rw [hfil, hA'card] at hcut
    have hratio := ballot_ratio k e
    rw [hnu] at hcut hBpos
    rw [hr]
    push_cast
    have hp : pUp n i (hgt n i x) = (ballot k (e + 1) : ℝ) / (ballot (k + 1) e : ℝ) := by
      field_simp
      linarith
    rw [hp]
    field_simp
    linear_combination 2 * hratio
  · -- no up-step is left: the height must go down
    have hun' : u = n := le_antisymm hun hge
    have hempty : (univ.filter fun w : DyckWordN n =>
        (List.ofFn w.1).take P.length = P ∧ hgt n (i + 1) w = hgt n i w + 1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [mem_filter, hPlen, ← take_succ_eq_iff i hi w P hPlen] at hw
      have h1 := count_true_take_le w (i + 1)
      rw [hw.2, List.count_append] at h1
      simp [← hu] at h1
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero] at hcut
    have hp : pUp n i (hgt n i x) = 0 := by
      rcases mul_eq_zero.mp hcut.symm with h | h
      · exact absurd h hBpos.ne'
      · exact h
    rw [hp, show 2 * n - i = e by omega]
    ring

end GapTwelve
end DyckCert
