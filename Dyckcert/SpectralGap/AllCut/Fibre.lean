/-
The structure of one deletion fibre
`U_T` (paper proof of Lemma `allcutclone`, first paragraph), and the clique
decomposition of the Dirichlet form.

Read the core `T` (an `(n−1)`-set) as the word `coreWord T` with a down-step at
each position not in `T`.  Its height ends at `−2`; let `s` be its first visit
to `−1`.  Then (`fibre_structure`):
* the completions `T + a` are exactly the down-steps `a` of `coreWord T` before
  time `s` (0-indexed `a < s`);
* `s = 2c − 1` with `c = |U_T|`;
* the last two letters before `s` are down-steps;
* if `c ≥ 2` the first letter is an up-step.
-/
import Dyckcert.SpectralGap.AllCut.Matroid
namespace DyckCert
namespace AllCut

open Finset MatroidPoincare Cliques Marginals

variable {n : ℕ}

/-! ## The clique decomposition of the Dirichlet form -/

/-- `⟨f, L f⟩ = ∑_T |U_T| V_{U_T}(f)`: every legal edge has a unique deletion
core (paper §"Swaps pay", eq. `cliques`). -/
theorem dirich_eq_sum_cliques (hn : 1 ≤ n) (f : DyckWordN n → ℝ) :
    dirich n f = ∑ T ∈ cores n, ((clique n T).card : ℝ) * varSum (clique n T) f := by
  simp only [card_mul_varSum]
  rw [← Finset.sum_div]
  have h1 : ∀ T ∈ cores n, ∑ x ∈ clique n T, ∑ y ∈ clique n T, (f x - f y) ^ 2
      = ∑ x, ∑ y, if x ∈ clique n T ∧ y ∈ clique n T then (f x - f y) ^ 2 else 0 := by
    intro T _
    have : ∀ x, (∑ y, if x ∈ clique n T ∧ y ∈ clique n T then (f x - f y) ^ 2 else 0)
        = if x ∈ clique n T then ∑ y ∈ clique n T, (f x - f y) ^ 2 else 0 := by
      intro x
      by_cases hx : x ∈ clique n T
      · simp only [hx, true_and, if_true]
        rw [Finset.sum_ite_mem, univ_inter]
      · simp [hx]
    rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_ite_mem, univ_inter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ x : DyckWordN n,
      ∑ T ∈ cores n, ∑ y, (if x ∈ clique n T ∧ y ∈ clique n T then (f x - f y) ^ 2 else 0)
        = ∑ y, ((cores n).filter fun T => x ∈ clique n T ∧ y ∈ clique n T).card
            * (f x - f y) ^ 2 := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun x _ => h2 x), Finset.sum_div]
  unfold dirich
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : x = y
  · subst hxy
    have : ¬ Adj n x x := fun h => h.1 rfl
    simp [this]
  by_cases hadj : Adj n x y
  · rw [if_pos hadj]
    have hc := clique_filter_of_adj n hadj
    rw [show cores n = (univ : Finset (Fin (2 * n))).powersetCard (n - 1) from rfl, hc,
      card_singleton]
    simp
  · rw [if_neg hadj]
    have hc := clique_filter_of_not_adj n hn hxy hadj
    rw [show cores n = (univ : Finset (Fin (2 * n))).powersetCard (n - 1) from rfl, hc,
      card_empty]
    simp

/-! ## The word of a core -/

/-- The word of a core `T`: up-steps exactly at `T`. -/
def coreWord (T : Finset (Fin (2 * n))) : Fin (2 * n) → Bool := fun i => decide (i ∈ T)

/-- Heights of the completion `T + a`: two more after position `a`. -/
lemma height_insertWord (T : Finset (Fin (2 * n))) (a : Fin (2 * n)) (ha : a ∉ T)
    (w : Fin (2 * n) → Bool) (hw : ∀ i, w i = true ↔ i ∈ insert a T) (t : ℕ) :
    height n w t = height n (coreWord T) t + if (a : ℕ) < t then 2 else 0 := by
  rw [height_eq_sum', height_eq_sum']
  have hterm : ∀ m : Fin (2 * n), (if (m : ℕ) < t then sgn (w m) else 0)
      = (if (m : ℕ) < t then sgn (coreWord T m) else 0)
        + (if a = m then (if (a : ℕ) < t then 2 else 0) else 0) := by
    intro m
    by_cases hma : a = m
    · subst hma
      have h1 : w a = true := (hw a).mpr (mem_insert_self _ _)
      have h2 : coreWord T a = false := by simp [coreWord, ha]
      by_cases hmt : (a : ℕ) < t
      · simp only [hmt, if_true, h1, h2, sgn]; norm_num
      · simp [hmt]
    · have h1 : w m = coreWord T m := by
        have := hw m
        simp only [mem_insert, Ne.symm hma, false_or] at this
        cases h : w m <;> simp only [coreWord] <;> simp_all
      simp [hma, h1]
  rw [Finset.sum_congr rfl (fun m _ => hterm m), Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

lemma height_coreWord_top {T : Finset (Fin (2 * n))} (hT : T.card = n - 1) (hn : 1 ≤ n) :
    height n (coreWord T) (2 * n) = -2 := by
  have hsplit := card_filter_lt_split (2 * n) (2 * n) (coreWord T)
  rw [min_self] at hsplit
  have hU : (univ.filter fun i : Fin (2 * n) => (i : ℕ) < 2 * n ∧ coreWord T i = true) = T := by
    ext i; simp [coreWord]
  rw [hU, hT] at hsplit
  unfold height
  rw [hU, hT]
  omega

lemma height_zero' (w : Fin (2 * n) → Bool) : height n w 0 = 0 := by
  simp [height]

/-- A member of `U_T` is `T + a`, with `a = addPos`. -/
lemma mem_clique_decomp {T : Finset (Fin (2 * n))} (hT : T.card = n - 1) (hn : 1 ≤ n)
    {x : DyckWordN n} (hx : x ∈ clique n T) :
    ∃ a : Fin (2 * n), a ∉ T ∧ upSet n x = insert a T ∧ addPos n T x = a := by
  obtain ⟨a, haT, hax⟩ := exists_insert_of_mem_clique n hT hn hx
  exact ⟨a, haT, hax, addPos_of_insert haT hax⟩

lemma addPos_injOn {T : Finset (Fin (2 * n))} (hT : T.card = n - 1) (hn : 1 ≤ n) :
    Set.InjOn (addPos n T) (clique n T : Set (DyckWordN n)) := by
  intro x hx y hy hxy
  obtain ⟨a, -, hax, hpa⟩ := mem_clique_decomp hT hn (mem_coe.mp hx)
  obtain ⟨b, -, hby, hpb⟩ := mem_clique_decomp hT hn (mem_coe.mp hy)
  have hab : a = b := Fin.ext (by rw [← hpa, ← hpb, hxy])
  exact upSet_injective n (by rw [hax, hby, hab])

lemma addPos_lt {T : Finset (Fin (2 * n))} (hT : T.card = n - 1) (hn : 1 ≤ n)
    {x : DyckWordN n} (hx : x ∈ clique n T) : addPos n T x < 2 * n := by
  obtain ⟨a, -, -, hpa⟩ := mem_clique_decomp hT hn hx
  rw [hpa]; exact a.isLt

/-- **Structure of a deletion fibre** (paper, proof of Lemma `allcutclone`):
with `s` the first visit of `coreWord T` to `−1`, the completions are the
down-steps before `s`, `s = 2c − 1`, the two letters before `s` are
down-steps, and for `c ≥ 2` the first letter is an up-step. -/
theorem fibre_structure {T : Finset (Fin (2 * n))} (hT : T.card = n - 1) (hn : 1 ≤ n)
    (hne : (clique n T).Nonempty) :
    ∃ s : ℕ, s ≤ 2 * n ∧ s + 1 = 2 * (clique n T).card ∧
      (∀ x ∈ clique n T, addPos n T x < s) ∧
      (∀ p : Fin (2 * n), p ∉ T → (p : ℕ) < s → ∃ x ∈ clique n T, addPos n T x = p) ∧
      (∀ p : Fin (2 * n), ((p : ℕ) + 1 = s ∨ (p : ℕ) + 2 = s) → p ∉ T) ∧
      (2 ≤ (clique n T).card → ∀ p : Fin (2 * n), (p : ℕ) = 0 → p ∈ T) := by
  classical
  have htop := height_coreWord_top hT hn
  have hex : ∃ t, height n (coreWord T) t < 0 := ⟨2 * n, by rw [htop]; norm_num⟩
  set s := Nat.find hex with hsdef
  have hs : height n (coreWord T) s < 0 := Nat.find_spec hex
  have hmin : ∀ t < s, 0 ≤ height n (coreWord T) t :=
    fun t ht => not_lt.mp (Nat.find_min hex ht)
  have hs2n : s ≤ 2 * n := Nat.find_min' hex (by rw [htop]; norm_num)
  have hs1 : 1 ≤ s := by
    by_contra h
    have h0 : s = 0 := by omega
    rw [h0, height_zero'] at hs
    exact lt_irrefl _ hs
  -- the letter before `s`
  have hstep1 := height_succ n (coreWord T) (s - 1) (by omega)
  rw [show s - 1 + 1 = s by omega] at hstep1
  have hprev := hmin (s - 1) (by omega)
  have hlet1 : coreWord T ⟨s - 1, by omega⟩ = false := by
    by_contra hc
    rw [Bool.not_eq_false] at hc
    rw [hc, if_pos rfl] at hstep1
    linarith
  rw [hlet1] at hstep1
  simp only [Bool.false_eq_true, if_false] at hstep1
  have hsv : height n (coreWord T) s = -1 := by linarith
  -- counting the completions
  have hsplit := card_filter_lt_split (2 * n) s (coreWord T)
  rw [min_eq_left hs2n] at hsplit
  have hhs := hsv
  unfold height at hhs
  set d := (univ.filter fun i : Fin (2 * n) => (i : ℕ) < s ∧ coreWord T i = false).card
    with hd
  have hx_of : ∀ x ∈ clique n T, ∃ a : Fin (2 * n), a ∉ T ∧ upSet n x = insert a T ∧
      addPos n T x = a ∧ (a : ℕ) < s := by
    intro x hx
    obtain ⟨a, haT, hax, hpa⟩ := mem_clique_decomp hT hn hx
    refine ⟨a, haT, hax, hpa, ?_⟩
    have hh := height_insertWord T a haT x.1
      (fun i => by rw [← mem_upSet, hax]) s
    have hd0 := x.2.1 s hs2n
    rw [hh, hsv] at hd0
    by_contra hc
    rw [if_neg hc] at hd0
    norm_num at hd0
  have hP2 : ∀ p : Fin (2 * n), p ∉ T → (p : ℕ) < s → ∃ x ∈ clique n T, addPos n T x = p := by
    intro p hpT hps
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨a₀, ha₀T, ha₀x, -, -⟩ := hx_of x₀ hx₀
    set w : Fin (2 * n) → Bool := fun i => decide (i ∈ insert p T) with hwdef
    have hw : ∀ i, w i = true ↔ i ∈ insert p T := fun i => by simp [hwdef]
    have hw0 : ∀ i, x₀.1 i = true ↔ i ∈ insert a₀ T := fun i => by rw [← mem_upSet, ha₀x]
    have hdy : IsDyck n w := by
      refine ⟨fun t ht => ?_, ?_⟩
      · rw [height_insertWord T p hpT w hw t]
        by_cases hpt : (p : ℕ) < t
        · have h1 := x₀.2.1 t ht
          rw [height_insertWord T a₀ ha₀T x₀.1 hw0 t] at h1
          rw [if_pos hpt]
          split_ifs at h1 <;> linarith
        · rw [if_neg hpt]
          linarith [hmin t (by omega)]
      · rw [height_insertWord T p hpT w hw, htop, if_pos p.isLt]
        norm_num
    refine ⟨⟨w, hdy⟩, ?_, ?_⟩
    · rw [mem_clique]
      intro i hi
      rw [mem_upSet]
      exact (hw i).mpr (mem_insert_of_mem hi)
    · refine addPos_of_insert hpT ?_
      ext i
      rw [mem_upSet]
      exact hw i
  have hcard : (clique n T).card = d := by
    refine Finset.card_bij (fun x hx => (⟨addPos n T x, addPos_lt hT hn hx⟩ : Fin (2 * n)))
      ?_ ?_ ?_
    · intro x hx
      obtain ⟨a, haT, -, hpa, has⟩ := hx_of x hx
      have : (⟨addPos n T x, addPos_lt hT hn hx⟩ : Fin (2 * n)) = a := Fin.ext hpa
      rw [this]
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨has, by simp [coreWord, haT]⟩
    · intro x hx y hy hxy
      exact addPos_injOn hT hn (mem_coe.mpr hx) (mem_coe.mpr hy) (Fin.mk.inj_iff.mp hxy)
    · intro p hp
      simp only [mem_filter, mem_univ, true_and, coreWord, decide_eq_false_iff_not] at hp
      obtain ⟨x, hx, hpx⟩ := hP2 p hp.2 hp.1
      exact ⟨x, hx, Fin.ext hpx⟩
  refine ⟨s, hs2n, ?_, fun x hx => ?_, hP2, ?_, ?_⟩
  · rw [hcard]
    omega
  · obtain ⟨a, -, -, hpa, has⟩ := hx_of x hx
    rw [hpa]; exact has
  · intro p hp
    rcases hp with hp | hp
    · have : p = ⟨s - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [this]
      simpa [coreWord] using hlet1
    · have hstep2 := height_succ n (coreWord T) (s - 2) (by omega)
      rw [show s - 2 + 1 = s - 1 by omega] at hstep2
      have hprev2 := hmin (s - 2) (by omega)
      have : p = ⟨s - 2, by omega⟩ := Fin.ext (by simp; omega)
      rw [this]
      intro hpT
      have hc : coreWord T ⟨s - 2, by omega⟩ = true := by simp [coreWord, hpT]
      rw [hc, if_pos rfl] at hstep2
      linarith
  · intro hc2 p hp0
    have hs3 : 3 ≤ s := by rw [hcard] at hc2; omega
    have h1 := hmin 1 (by omega)
    have hstep0 := height_succ n (coreWord T) 0 (by omega)
    rw [height_zero', zero_add] at hstep0
    have : p = ⟨0, by omega⟩ := Fin.ext (by simp [hp0])
    rw [this]
    by_contra hpT
    have hc : coreWord T ⟨0, by omega⟩ = false := by simp [coreWord, hpT]
    rw [hc] at hstep0
    simp only [Bool.false_eq_true, if_false] at hstep0
    linarith

end AllCut
end DyckCert
