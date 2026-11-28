/-
The one-step transition law of the height chain (paper, proof of
Lemma `lem:allcutframe`: "The ballot count for the remaining `r = ℓ − k` steps gives
`Pr(H_{k+1} = h+1 | H_k = h) = (h+2)(r−h)/(2r(h+1))`").

We prove it in the cross-multiplied form
`h (q+h+1) · #{H_k = h, H_{k+1} = h+1} = (h+2) q · #{H_k = h, H_{k+1} = h−1}`
(`2q = r − h`), from the ballot numbers of `Bridge`, and deduce the forward identity
`E[z(H_{k+1}) | H_k] = (1 − 2/r) z(H_k) + 3` for `z(h) = h(h+2)`.
-/
import Dyckcert.SpectralGap.AllCutFrame.Basic
namespace DyckCert
namespace ACF

open Finset Bridge

variable {n : ℕ}

/-- The ballot cross identity `a(q+a+1) B_{q-1}(a+1) = q(a+2) B_q(a-1)`, with
`q = Q+1`, `a = A+1`. -/
lemma ballot_cross (Q A : ℕ) :
    (A + 1) * (Q + A + 3) * ballot Q (A + 2) = (Q + 1) * (A + 3) * ballot (Q + 1) A := by
  have h1 := ballot_closed Q (A + 2)
  have h2 := ballot_closed (Q + 1) A
  have h3 := Nat.choose_succ_right_eq (2 * Q + A + 2) Q
  have e1 : 2 * Q + (A + 2) = 2 * Q + A + 2 := by ring
  have e2 : 2 * (Q + 1) + A = 2 * Q + A + 2 := by ring
  rw [e1] at h1
  rw [e2] at h2
  have e3 : 2 * Q + A + 2 - Q = Q + A + 2 := by omega
  rw [e3] at h3
  apply Nat.eq_of_mul_eq_mul_left (show 0 < Q + A + 2 by omega)
  zify at h1 h2 h3 ⊢
  linear_combination ((Q : ℤ) + A + 2) * ((A : ℤ) + 1) * h1
    - ((Q : ℤ) + 1) * ((A : ℤ) + 3) * h2 - ((A : ℤ) + 3) * ((A : ℤ) + 1) * h3

/-- Counting Dyck words by a set of admissible prefixes of length `j`, on each of which
the completion count is the same ballot number `c`. -/
lemma card_prefix_mem (S : Finset (List Bool)) (j c : ℕ)
    (hS : ∀ p ∈ S, p.length = j ∧ nonNegFrom 0 p = true ∧ p.count true ≤ n ∧
      p.count false ≤ n)
    (hc : ∀ p ∈ S, ballot (n - p.count true) (endHeight 0 p) = c) :
    (univ.filter fun y : DyckWordN n => (List.ofFn y.1).take j ∈ S).card = S.card * c := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun y : DyckWordN n => (List.ofFn y.1).take j)
    (t := S)]
  · rw [Finset.sum_congr rfl (g := fun _ => c)]
    · simp
    · intro p hp
      rw [Finset.filter_filter]
      have hset : (univ.filter fun y : DyckWordN n =>
            (List.ofFn y.1).take j ∈ S ∧ (List.ofFn y.1).take j = p)
          = univ.filter fun y : DyckWordN n => (List.ofFn y.1).take p.length = p := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [(hS p hp).1]
        constructor
        · rintro ⟨_, h⟩; exact h
        · intro h; exact ⟨h ▸ hp, h⟩
      rw [hset, card_dyckWordN_prefix n p (hS p hp).2.1 (hS p hp).2.2.1 (hS p hp).2.2.2,
        hc p hp]
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy
    exact hy

/-! ## Prefix lists of Dyck words -/

lemma upCount_eq_count (y : Fin (2 * n) → Bool) (j : ℕ) :
    TwoEnded.upCount n y j = ((List.ofFn y).take j).count true :=
  (count_take_ofFn_bool y true j).symm

lemma take_succ_ofFn (y : Fin (2 * n) → Bool) (k : ℕ) (hk : k < 2 * n) :
    (List.ofFn y).take (k + 1) = (List.ofFn y).take k ++ [y ⟨k, hk⟩] := by
  rw [List.take_add_one]
  simp [hk]

lemma take_mem_pathSet (y : DyckWordN n) (k : ℕ) (hk : k ≤ 2 * n) :
    (List.ofFn y.1).take k
      ∈ pathSet (TwoEnded.upCount n y.1 k) (k - TwoEnded.upCount n y.1 k) 0 := by
  have hU := TwoEnded.upCount_le_self n y.1 k
  rw [mem_pathSet]
  refine ⟨?_, (upCount_eq_count y.1 k).symm, ?_⟩
  · rw [List.length_take, List.length_ofFn]; omega
  · have hnn := ((isDyck_iff n y.1).mp y.2).2
    rw [← List.take_append_drop k (List.ofFn y.1), nonNegFrom_append] at hnn
    exact hnn.1

/-- The fibre `{U_k = u, U_{k+1} = u + [b]}` as a prefix event. -/
lemma fiber_eq_prefix (k u : ℕ) (hk : k < 2 * n) (b : Bool) :
    (univ.filter fun y : DyckWordN n =>
        TwoEnded.upCount n y.1 k = u ∧ TwoEnded.upCount n y.1 (k + 1) = u + b.toNat)
      = univ.filter fun y : DyckWordN n =>
        (List.ofFn y.1).take (k + 1) ∈ (pathSet u (k - u) 0).image (fun p => p ++ [b]) := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  rw [take_succ_ofFn y.1 k hk, upCount_eq_count, upCount_eq_count, take_succ_ofFn y.1 k hk,
    List.count_append]
  constructor
  · rintro ⟨h1, h2⟩
    have hb : y.1 ⟨k, hk⟩ = b := by
      rw [h1] at h2
      cases hy : y.1 ⟨k, hk⟩ <;> cases b <;> simp_all
    refine ⟨(List.ofFn y.1).take k, ?_, by rw [hb]⟩
    have := take_mem_pathSet y k hk.le
    rwa [upCount_eq_count, h1] at this
  · rintro ⟨p, hp, he⟩
    obtain ⟨e1, e2⟩ := List.append_inj' he.symm (by simp)
    have hpc := (mem_pathSet.mp hp).2.1
    rw [e1, hpc]
    refine ⟨rfl, ?_⟩
    have : y.1 ⟨k, hk⟩ = b := by
      have := congrArg List.head? e2; simpa using this
    rw [this]
    cases b <;> simp

lemma card_pathSet_image (u d : ℕ) (b : Bool) :
    ((pathSet u d 0).image (fun p => p ++ [b])).card = pathCount u d 0 := by
  rw [Finset.card_image_of_injective _ (fun p q h => List.append_cancel_right h)]
  rfl

/-- Number of Dyck words with `U_k = u` and an up-step at position `k`. -/
lemma card_fiber_up (k u : ℕ) (hk : k < 2 * n) (h2u : k ≤ 2 * u) (huk : u ≤ k) (hun : u < n)
    (hkun : k - u ≤ n) :
    (univ.filter fun y : DyckWordN n =>
        TwoEnded.upCount n y.1 k = u ∧ TwoEnded.upCount n y.1 (k + 1) = u + 1).card
      = pathCount u (k - u) 0 * ballot (n - u - 1) (2 * u + 1 - k) := by
  have := fiber_eq_prefix (n := n) k u hk true
  simp only [Bool.toNat_true] at this
  rw [this, card_prefix_mem _ (k + 1) (ballot (n - u - 1) (2 * u + 1 - k)),
    card_pathSet_image]
  · intro p' hp'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨hl, hc, hnn⟩ := mem_pathSet.mp hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.length_append, hl]; simp; omega
    · rw [nonNegFrom_append]; exact ⟨hnn, by simp⟩
    · rw [List.count_append, hc]; simp; omega
    · have := count_true_add_count_false p
      rw [List.count_append]; simp; omega
  · intro p' hp'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨hl, hc, hnn⟩ := mem_pathSet.mp hp
    have hnn' : nonNegFrom 0 (p ++ [true]) = true := by
      rw [nonNegFrom_append]; exact ⟨hnn, by simp⟩
    have he := endHeight_add_count (p ++ [true]) 0 hnn'
    have hcf := count_true_add_count_false p
    rw [List.count_append, List.count_append, hc] at he
    simp at he
    rw [List.count_append, hc]
    simp
    congr 1
    omega

/-- Number of Dyck words with `U_k = u` and a down-step at position `k`. -/
lemma card_fiber_down (k u : ℕ) (hk : k < 2 * n) (h2u : k < 2 * u) (huk : u ≤ k)
    (hkun : k - u + 1 ≤ n) (hun : u ≤ n) :
    (univ.filter fun y : DyckWordN n =>
        TwoEnded.upCount n y.1 k = u ∧ TwoEnded.upCount n y.1 (k + 1) = u).card
      = pathCount u (k - u) 0 * ballot (n - u) (2 * u - k - 1) := by
  have := fiber_eq_prefix (n := n) k u hk false
  simp only [Bool.toNat_false, add_zero] at this
  rw [this, card_prefix_mem _ (k + 1) (ballot (n - u) (2 * u - k - 1)), card_pathSet_image]
  · intro p' hp'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨hl, hc, hnn⟩ := mem_pathSet.mp hp
    have hcf := count_true_add_count_false p
    have he := endHeight_add_count p 0 hnn
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.length_append, hl]; simp; omega
    · rw [nonNegFrom_append]
      refine ⟨hnn, ?_⟩
      rw [show endHeight 0 p = (2 * u - k - 1) + 1 by omega]
      simp
    · rw [List.count_append, hc]; simp; omega
    · rw [List.count_append]; simp; omega
  · intro p' hp'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨hl, hc, hnn⟩ := mem_pathSet.mp hp
    have hcf := count_true_add_count_false p
    have he0 := endHeight_add_count p 0 hnn
    have hnn' : nonNegFrom 0 (p ++ [false]) = true := by
      rw [nonNegFrom_append]
      refine ⟨hnn, ?_⟩
      rw [show endHeight 0 p = (2 * u - k - 1) + 1 by omega]
      simp
    have he := endHeight_add_count (p ++ [false]) 0 hnn'
    rw [List.count_append, List.count_append, hc] at he
    simp at he
    rw [List.count_append, hc]
    simp
    congr 1; omega

/-! ## The cross identity and the forward identity -/

lemma height_eq_up (w : Fin (2 * n) → Bool) (j : ℕ) (hj : j ≤ 2 * n) :
    height n w j = 2 * (TwoEnded.upCount n w j : ℤ) - j := by
  have h := card_filter_lt_split (2 * n) j w
  rw [min_eq_left hj] at h
  simp only [height, TwoEnded.upCount]
  omega

lemma upCount_total (y : DyckWordN n) : TwoEnded.upCount n y.1 (2 * n) = n := by
  rw [TwoEnded.upCount_full]
  exact card_true_of_isDyck y.1 y.2

lemma upCount_le_n (y : DyckWordN n) (j : ℕ) (hj : j ≤ 2 * n) :
    TwoEnded.upCount n y.1 j ≤ n := by
  have := TwoEnded.upCount_mono n y.1 hj
  rw [upCount_total] at this
  exact this

/-- **The cross identity** `a(q+a+1) N⁺ = (a+2) q N⁻` (`a = 2u − k`, `q = n − u`). -/
lemma cross_count (k u : ℕ) (hk : k < 2 * n) (h2u : k ≤ 2 * u) (huk : u ≤ k)
    (hun : u ≤ n) :
    (2 * u - k) * ((n - u) + (2 * u - k) + 1) *
        (univ.filter fun y : DyckWordN n =>
          TwoEnded.upCount n y.1 k = u ∧ TwoEnded.upCount n y.1 (k + 1) = u + 1).card
      = (2 * u - k + 2) * (n - u) *
        (univ.filter fun y : DyckWordN n =>
          TwoEnded.upCount n y.1 k = u ∧ TwoEnded.upCount n y.1 (k + 1) = u).card := by
  rcases Nat.eq_or_lt_of_le h2u with he | hlt
  · -- `a = 0`: no down-step is possible
    have hempty : (univ.filter fun y : DyckWordN n =>
        TwoEnded.upCount n y.1 k = u ∧ TwoEnded.upCount n y.1 (k + 1) = u) = ∅ := by
      apply Finset.filter_false_of_mem
      rintro y - ⟨-, h2⟩
      have hh := height_eq_up y.1 (k + 1) (by omega)
      have hnn := y.2.1 (k + 1) (by omega)
      rw [h2] at hh
      push_cast at hh
      omega
    rw [hempty, Finset.card_empty, ← he]
    simp
  · rcases Nat.eq_or_lt_of_le hun with hun' | hun'
    · -- `q = 0`: no up-step is possible
      have hempty : (univ.filter fun y : DyckWordN n =>
          TwoEnded.upCount n y.1 k = u ∧ TwoEnded.upCount n y.1 (k + 1) = u + 1) = ∅ := by
        apply Finset.filter_false_of_mem
        rintro y - ⟨-, h2⟩
        have := upCount_le_n y (k + 1) (by omega)
        omega
      rw [hempty, Finset.card_empty, hun']
      simp
    · rw [card_fiber_up k u hk h2u huk hun' (by omega),
        card_fiber_down k u hk hlt huk (by omega) hun]
      obtain ⟨A, hA⟩ : ∃ A, 2 * u - k = A + 1 := ⟨2 * u - k - 1, by omega⟩
      obtain ⟨Q, hQ⟩ : ∃ Q, n - u = Q + 1 := ⟨n - u - 1, by omega⟩
      have e1 : n - u - 1 = Q := by omega
      have e2 : 2 * u + 1 - k = A + 2 := by omega
      have e3 : 2 * u - k - 1 = A := by omega
      rw [e1, e2, e3, hA, hQ]
      have hb := ballot_cross Q A
      set C := pathCount u (k - u) 0
      calc (A + 1) * (Q + 1 + (A + 1) + 1) * (C * ballot Q (A + 2))
          = C * ((A + 1) * (Q + A + 3) * ballot Q (A + 2)) := by ring
        _ = C * ((Q + 1) * (A + 3) * ballot (Q + 1) A) := by rw [hb]
        _ = (A + 1 + 2) * (Q + 1) * (C * ballot (Q + 1) A) := by ring

/-- `z(h) = h(h+2)`, the variable in which the height chain is linear. -/
noncomputable def zf (h : ℤ) : ℝ := (h : ℝ) * ((h : ℝ) + 2)

/-- **Forward identity**: `E[z(H_{k+1}) | H_k] = (1 − 2/r) z(H_k) + 3`, `r = ℓ − k`. -/
theorem forward_identity (k : ℕ) (hk : k < 2 * n) (x : DyckWordN n) :
    condAvg n (fun y : DyckWordN n => height n y.1 k) (fun y => zf (height n y.1 (k + 1))) x
      = ((((2 * n : ℕ) : ℝ) - k - 2) / (((2 * n : ℕ) : ℝ) - k)) * zf (height n x.1 k) + 3 := by
  set a := height n x.1 k with ha
  set u := TwoEnded.upCount n x.1 k with hu
  have hau : a = 2 * (u : ℤ) - k := height_eq_up x.1 k hk.le
  have h2u : k ≤ 2 * u := by have := x.2.1 k hk.le; omega
  have huk : u ≤ k := TwoEnded.upCount_le_self n x.1 k
  have hun : u ≤ n := upCount_le_n x k hk.le
  set Φp := univ.filter fun y : DyckWordN n =>
    TwoEnded.upCount n y.1 k = u ∧ TwoEnded.upCount n y.1 (k + 1) = u + 1 with hΦp
  set Φm := univ.filter fun y : DyckWordN n =>
    TwoEnded.upCount n y.1 k = u ∧ TwoEnded.upCount n y.1 (k + 1) = u with hΦm
  have hstep : ∀ y : DyckWordN n, TwoEnded.upCount n y.1 (k + 1) = TwoEnded.upCount n y.1 k ∨
      TwoEnded.upCount n y.1 (k + 1) = TwoEnded.upCount n y.1 k + 1 := by
    intro y
    have h1 := Marginals.upCount_succ_le n y.1 k
    have h2 := TwoEnded.upCount_mono n y.1 (show k ≤ k + 1 by omega)
    omega
  have hHk : ∀ y : DyckWordN n, height n y.1 k = a ↔ TwoEnded.upCount n y.1 k = u := by
    intro y
    have := height_eq_up y.1 k hk.le
    omega
  have hΦ : (univ.filter fun y : DyckWordN n => height n y.1 k = a) = Φp ∪ Φm := by
    ext y
    simp only [hΦp, hΦm, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hHk]
    constructor
    · intro h
      rcases hstep y with h' | h'
      · right; exact ⟨h, by omega⟩
      · left; exact ⟨h, by omega⟩
    · rintro (h | h) <;> exact h.1
  have hdisj : Disjoint Φp Φm := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    simp only [hΦp, hΦm, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hplus : ∀ y ∈ Φp, zf (height n y.1 (k + 1)) = zf (a + 1) := by
    intro y hy
    simp only [hΦp, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have := height_eq_up y.1 (k + 1) hk
    rw [hy.2] at this
    congr 1
    push_cast at this
    omega
  have hminus : ∀ y ∈ Φm, zf (height n y.1 (k + 1)) = zf (a - 1) := by
    intro y hy
    simp only [hΦm, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have := height_eq_up y.1 (k + 1) hk
    rw [hy.2] at this
    congr 1
    push_cast at this
    omega
  have hcross := cross_count (n := n) k u hk h2u huk hun
  rw [← hΦp, ← hΦm] at hcross
  set P : ℝ := (Φp.card : ℝ) with hP
  set M : ℝ := (Φm.card : ℝ) with hM
  have hcross' : ((a : ℝ)) * (((n : ℝ) - u) + (a : ℝ) + 1) * P
      = ((a : ℝ) + 2) * ((n : ℝ) - u) * M := by
    have := congrArg (Nat.cast : ℕ → ℝ) hcross
    push_cast [Nat.cast_sub h2u, Nat.cast_sub hun] at this
    rw [hau]
    push_cast
    linarith
  have hxmem : x ∈ Φp ∪ Φm := by rw [← hΦ]; simp [ha]
  have hPM : 0 < P + M := by
    rw [hP, hM, ← Nat.cast_add, ← Finset.card_union_of_disjoint hdisj]
    exact_mod_cast Finset.card_pos.mpr ⟨x, hxmem⟩
  have hr : (0 : ℝ) < ((2 * n : ℕ) : ℝ) - k := by
    have : (k : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast hk
    linarith
  have hsum : ∑ y ∈ Φp ∪ Φm, zf (height n y.1 (k + 1)) = P * zf (a + 1) + M * zf (a - 1) := by
    rw [Finset.sum_union hdisj, Finset.sum_congr rfl hplus, Finset.sum_congr rfl hminus,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hcardU : (((Φp ∪ Φm).card : ℕ) : ℝ) = P + M := by
    rw [Finset.card_union_of_disjoint hdisj]; push_cast; rfl
  have key : (((2 * n : ℕ) : ℝ) - k) * (P * zf (a + 1) + M * zf (a - 1))
      = (P + M) * ((((2 * n : ℕ) : ℝ) - k - 2) * zf a + 3 * (((2 * n : ℕ) : ℝ) - k)) := by
    have hak : (a : ℝ) = 2 * (u : ℝ) - k := by rw [hau]; push_cast; ring
    simp only [zf]
    push_cast
    rw [hak] at hcross' ⊢
    linear_combination 4 * hcross'
  show avgOn n (univ.filter fun y : DyckWordN n => height n y.1 k = a)
      (fun y => zf (height n y.1 (k + 1))) = _
  rw [avgOn, hΦ, hsum, hcardU, div_eq_iff hPM.ne']
  field_simp
  linear_combination key

end ACF
end DyckCert
