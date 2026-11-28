/-
The paper's concluding remark `rem:exactgap` (§`sec:concl`), "The exact spectral
gap".  It contains three mathematical statements:

1. the gap identity `gap(L_n) = min{n, gap(N_{0,n−1})}` for `n ≥ 2`, furnished
   by the clone-sector decomposition `eq:sectors` (`Sectors.lean`) together with
   the exact quotient `eq:quotient` (`Quotient.lean`) and the exact upper bound
   `gap(L_n) ≤ n` (`GapUpperExact.lean`);
2. `gap(L_n) = n` for all `n ≥ 2` is equivalent to `gap(N_{0,m}) ≥ m + 1`
   for all `m`;
3. via Lemma `lem:heatbath` (`N_{h,L} ⪰ 4 Q_{h,L}`, here `nativeForm_ge_heatBath`),
   `gap(N_{0,m}) ≥ m + 1` would follow from
   `Q_{0,m} ⪰ ((m+1)/4)(I − Π_const)`.

The numerical evidence and the conjecture itself are not formalized.

CONVENTIONS (Rayleigh-quotient form, as in the rest of the development).

* On Dyck words: `DyckPoincare n c` says `c · nrm2 n f ≤ dirich n f` for every
  mean-zero `f` (i.e. `gap(L_n) ≥ c`); `DyckGapEq n c` adds a nonzero
  mean-zero witness with `dirich n f ≤ c · nrm2 n f`, so it says exactly
  `gap(L_n) = c` (the infimum of the Rayleigh quotient is `c` and attained).
* On `E_{0,m}`: `MotzkinPoincare m c` says `c · Σ_C w(C) g(C)² ≤ nativeForm 0 m g`
  for every `g` of `w`-weighted mean zero, i.e. `gap(N_{0,m}) ≥ c`;
  `MotzkinGapEq m c` adds a nonzero centred witness, i.e. `gap(N_{0,m}) = c`.
  Weights are the unnormalised `mWeight` of `eq:weights`; both the norm and the form
  are `Z_{0,m}` times the paper's normalised ones, so all Rayleigh quotients
  (hence all gaps) coincide with the paper's.  On the Dyck side the measure is
  uniform and unnormalised, again a common factor of the two sides.
* When `E_{0,m}` is a single state (`m ≤ 1`) there is no nonzero centred
  function, so `MotzkinPoincare m c` holds for every `c` and `MotzkinGapEq m c`
  for none: `gap(N_{0,m}) = +∞`.  With this convention the gap identity holds also at
  `n = 2` (`min{2, +∞} = 2 = gap(L_2)`).

MAIN RESULTS.
* `dyckPoincare_iff` : for `n ≥ 2` and every real `c`,
  `DyckPoincare n c ↔ c ≤ n ∧ MotzkinPoincare (n − 1) c`.
  (The set of admissible constants for `L_n` is `(−∞, n] ∩` that of
  `N_{0,n−1}`; taking suprema gives `gap(L_n) = min{n, gap(N_{0,n−1})}`.)
* `gap_identity` : the literal identity, attainment included: for `n ≥ 2`,
  `DyckGapEq n c ↔ c ≤ n ∧ MotzkinPoincare (n−1) c ∧ (c = n ∨ MotzkinGapEq (n−1) c)`,
  i.e. `gap(L_n) = c ↔ c = min{n, gap(N_{0,n−1})}`.
* `gap_identity_two` : the edge case `n = 2` (`gap(N_{0,1}) = +∞`):
  `DyckGapEq 2 c ↔ c = 2`.
* `conjecture_iff` / `conjecture_iff_all` (statement 2):
  `(∀ n ≥ 2, DyckGapEq n n) ↔ (∀ m ≥ 1, MotzkinPoincare m (m+1))`, and the same
  with `∀ m` (the case `m = 0` being vacuous).
* `motzkinPoincare_of_heatBath` (statement 3): `HeatBathVariance m`, i.e.
  `((m+1)/4) · Var_w(g) ≤ heatBathForm 0 m g` for all `g`, implies
  `MotzkinPoincare m (m+1)`; `conjecture_of_heatBath` chains this with statement 2.

Nothing here is admitted or assumed.
-/
import Dyckcert.SpectralGap.GapAssembly
import Dyckcert.SpectralGap.GapUpperExact
namespace DyckCert

open Finset

namespace ExactGapRemark

/-! ## The Rayleigh-quotient predicates -/

/-- `gap(L_n) ≥ c`: the Poincaré inequality for the Dyck transposition chain. -/
def DyckPoincare (n : ℕ) (c : ℝ) : Prop :=
  ∀ f : DyckWordN n → ℝ, (∑ x, f x) = 0 → c * nrm2 n f ≤ dirich n f

/-- `gap(L_n) = c`: the Poincaré inequality with constant `c` together with a
nonzero mean-zero function whose Rayleigh quotient is at most `c`. -/
def DyckGapEq (n : ℕ) (c : ℝ) : Prop :=
  DyckPoincare n c ∧
    ∃ f : DyckWordN n → ℝ, (∑ x, f x) = 0 ∧ (∃ x, f x ≠ 0) ∧ dirich n f ≤ c * nrm2 n f

/-- `gap(N_{0,m}) ≥ c`: the weighted Poincaré inequality for the native exchange
form on `E_{0,m}`, tested on `w`-centred functions (unnormalised weights
`mWeight`). -/
def MotzkinPoincare (m : ℕ) (c : ℝ) : Prop :=
  ∀ g : MotzkinState 0 m → ℝ, (∑ C, (mWeight C.val : ℝ) * g C) = 0 →
    c * (∑ C, (mWeight C.val : ℝ) * g C ^ 2) ≤ nativeForm 0 m g

/-- `gap(N_{0,m}) = c`: the weighted Poincaré inequality with constant `c`
together with a nonzero centred witness of Rayleigh quotient at most `c`. -/
def MotzkinGapEq (m : ℕ) (c : ℝ) : Prop :=
  MotzkinPoincare m c ∧
    ∃ g : MotzkinState 0 m → ℝ, (∑ C, (mWeight C.val : ℝ) * g C) = 0 ∧ (∃ C, g C ≠ 0) ∧
      nativeForm 0 m g ≤ c * (∑ C, (mWeight C.val : ℝ) * g C ^ 2)

/-! ## Lifting a function on `E_{0,n−1}` to Dyck words -/

/-- Every clone involution (the degenerate one included) preserves occupancy. -/
lemma occ_cloneMap (n : ℕ) (j : Fin n) (x : DyckWordN n) :
    occ n (cloneMap n j x).1 = occ n x.1 := by
  by_cases h : 2 * (j : ℕ) + 2 < 2 * n
  · have hj : (j : ℕ) < n - 1 := by omega
    have he : cloneMap n j x = cloneB n ⟨j, hj⟩ x := rfl
    rw [he]
    exact occ_cloneB n _ x
  · rw [cloneMap_val, cloneSwap_of_not j h]

/-- The pullback of `g` along the occupancy map. -/
def liftM (n : ℕ) (hn : 1 ≤ n) (g : MotzkinState 0 (n - 1) → ℝ) : DyckWordN n → ℝ :=
  fun x => g (occState n hn x)

lemma cloneInv_liftM (n : ℕ) (hn : 1 ≤ n) (g : MotzkinState 0 (n - 1) → ℝ) :
    CloneInv n (liftM n hn g) := fun j x => by
  unfold liftM
  congr 1
  exact MotzkinState.ext (occ_cloneMap n j x)

@[simp] lemma descend_liftM (n : ℕ) (hn : 1 ≤ n) (g : MotzkinState 0 (n - 1) → ℝ) :
    descend n hn (liftM n hn g) = g := by
  funext C
  simp [descend, liftM]

/-- The lift transports mean, norm and Dirichlet form exactly. -/
lemma liftM_transport (n : ℕ) (hn : 1 ≤ n) (g : MotzkinState 0 (n - 1) → ℝ) :
    (∑ x, liftM n hn g x) = (∑ C, (mWeight C.val : ℝ) * g C) ∧
      nrm2 n (liftM n hn g) = (∑ C, (mWeight C.val : ℝ) * g C ^ 2) ∧
      dirich n (liftM n hn g) = nativeForm 0 (n - 1) g := by
  have hf := cloneInv_liftM n hn g
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_descend n hn _ hf, descend_liftM]
  · rw [show nrm2 n (liftM n hn g) = _ from nrm2_descend n hn _ hf, descend_liftM]
  · rw [dirich_descend n hn _ hf, descend_liftM]

/-- A clone-invariant `f` and its descent: mean, norm and Dirichlet form. -/
lemma descend_transport (n : ℕ) (hn : 1 ≤ n) (f : DyckWordN n → ℝ) (hf : CloneInv n f) :
    (∑ C, (mWeight C.val : ℝ) * descend n hn f C) = (∑ x, f x) ∧
      (∑ C, (mWeight C.val : ℝ) * descend n hn f C ^ 2) = nrm2 n f ∧
      nativeForm 0 (n - 1) (descend n hn f) = dirich n f :=
  ⟨(sum_descend n hn f hf).symm, (nrm2_descend n hn f hf).symm,
    (dirich_descend n hn f hf).symm⟩

/-! ## The gap identity, Poincaré form -/

lemma nrm2_pos_of_ne {n : ℕ} (f : DyckWordN n → ℝ) (x : DyckWordN n) (hx : f x ≠ 0) :
    0 < nrm2 n f := by
  unfold nrm2
  exact Finset.sum_pos' (fun y _ => sq_nonneg (f y))
    ⟨x, mem_univ x, lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hx))⟩

/-- `gap(L_n) ≤ n` in Poincaré form: no constant above `n` is admissible. -/
lemma le_of_dyckPoincare {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hP : DyckPoincare n c) :
    c ≤ n := by
  obtain ⟨f, hf0, ⟨x, hx⟩, hle⟩ := gap_upper_exact n hn
  have h2 : dirich n f ≤ n * nrm2 n f := hle
  exact le_of_mul_le_mul_right ((hP f hf0).trans h2) (nrm2_pos_of_ne f x hx)

/-- **The gap identity, Poincaré form.**  For `n ≥ 2` and every real `c`, the constant
`c` is admissible for `L_n` iff `c ≤ n` and `c` is admissible for `N_{0,n−1}`.
Equivalently `gap(L_n) = min{n, gap(N_{0,n−1})}` (with `gap = +∞` on a
one-point space, which is the case `n = 2`). -/
theorem dyckPoincare_iff (n : ℕ) (hn : 2 ≤ n) (c : ℝ) :
    DyckPoincare n c ↔ (c ≤ n ∧ MotzkinPoincare (n - 1) c) := by
  have hn1 : 1 ≤ n := by omega
  constructor
  · intro hP
    refine ⟨le_of_dyckPoincare hn hP, fun g hg => ?_⟩
    obtain ⟨hs, hN, hE⟩ := liftM_transport n hn1 g
    have h := hP (liftM n hn1 g) (hs.trans hg)
    rwa [hN, hE] at h
  · rintro ⟨hcn, hM⟩ f hf0
    rcases lt_or_ge c 0 with hc | hc
    · have h1 := nrm2_nonneg n f
      have h2 := dirich_nonneg n f
      nlinarith
    · refine gap_of_invariant_sector hn c hc hcn (fun g hg hginv => ?_) f hf0
      obtain ⟨hs, hN, hE⟩ := descend_transport n hn1 g (cloneInv_of_cloneSwap hginv)
      have h := hM (descend n hn1 g) (hs.trans hg)
      rwa [hN, hE] at h

/-! ## The gap identity, literal form `gap(L_n) = min{n, gap(N_{0,n−1})}` -/

/-- **The gap identity, literal form.**  For `n ≥ 2` and every real `c`,
`gap(L_n) = c` iff `c = min{n, gap(N_{0,n−1})}`, the latter spelled out as
`c ≤ n`, `c ≤ gap(N_{0,n−1})`, and (`c = n` or `c = gap(N_{0,n−1})`).

Beyond `dyckPoincare_iff` this proves attainment: if `gap(L_n) = c < n`,
an extremal `f` must be clone-invariant (its non-invariant part is charged at
rate `n > c` by `sector_reduction`), so it descends to an extremal function of
`N_{0,n−1}`. -/
theorem gap_identity (n : ℕ) (hn : 2 ≤ n) (c : ℝ) :
    DyckGapEq n c ↔
      (c ≤ n ∧ MotzkinPoincare (n - 1) c ∧ (c = n ∨ MotzkinGapEq (n - 1) c)) := by
  have hn1 : 1 ≤ n := by omega
  constructor
  · rintro ⟨hP, f, hf0, ⟨x, hx⟩, hle⟩
    obtain ⟨hcn, hM⟩ := (dyckPoincare_iff n hn c).1 hP
    refine ⟨hcn, hM, ?_⟩
    rcases eq_or_lt_of_le hcn with heq | hlt
    · exact Or.inl heq
    right
    refine ⟨hM, ?_⟩
    have hmain := sector_reduction hn f
    have hortho : nrm2 n (fun x => f x - Pinv n f x) = nrm2 n f - nrm2 n (Pinv n f) :=
      nrm2_sub_pinvN f n
    rw [hortho] at hmain
    have hp0 : ∑ x, Pinv n f x = 0 := (sum_pinv f).trans hf0
    have hPp := hP (Pinv n f) hp0
    have hd : 0 ≤ nrm2 n f - nrm2 n (Pinv n f) := by
      rw [← hortho]; exact nrm2_nonneg _ _
    have hprod : ((n : ℝ) - c) * (nrm2 n f - nrm2 n (Pinv n f)) ≤ 0 := by nlinarith
    have hD : nrm2 n f - nrm2 n (Pinv n f) = 0 := by
      by_contra hne
      have hpos : 0 < nrm2 n f - nrm2 n (Pinv n f) := lt_of_le_of_ne hd (Ne.symm hne)
      have := mul_pos (sub_pos.mpr hlt) hpos
      linarith
    have hinv : CloneInv n (Pinv n f) := fun j y => pinv_invariant f j y
    obtain ⟨hs, hN, hE⟩ := descend_transport n hn1 (Pinv n f) hinv
    have hfpos := nrm2_pos_of_ne f x hx
    refine ⟨descend n hn1 (Pinv n f), hs.trans hp0, ?_, ?_⟩
    · by_contra hzero
      push Not at hzero
      have h0 : nrm2 n (Pinv n f) = 0 := by
        rw [← hN]
        exact Finset.sum_eq_zero fun C _ => by rw [hzero C]; ring
      linarith
    · rw [hN, hE]
      nlinarith
  · rintro ⟨hcn, hM, hcase⟩
    refine ⟨(dyckPoincare_iff n hn c).2 ⟨hcn, hM⟩, ?_⟩
    rcases hcase with rfl | ⟨_, g, hg0, ⟨C, hC⟩, hle⟩
    · obtain ⟨f, hf0, hx, hle⟩ := gap_upper_exact n hn
      exact ⟨f, hf0, hx, hle⟩
    · obtain ⟨hs, hN, hE⟩ := liftM_transport n hn1 g
      refine ⟨liftM n hn1 g, hs.trans hg0, ⟨canonWord n hn1 C, ?_⟩, ?_⟩
      · simpa [liftM] using hC
      · rw [hN, hE]; exact hle

/-! ## One-point spaces: `gap = +∞` (the edge cases `m = 0, 1`) -/

/-- On a one-point `E_{0,m}` every constant is admissible. -/
lemma motzkinPoincare_of_subsingleton (m : ℕ) (hsub : ∀ a b : MotzkinState 0 m, a = b)
    (c : ℝ) : MotzkinPoincare m c := by
  intro g hg
  rcases isEmpty_or_nonempty (MotzkinState 0 m) with he | hne
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    exact nativeForm_nonneg 0 m g
  · obtain ⟨a⟩ := hne
    have hu : (univ : Finset (MotzkinState 0 m)) = {a} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨mem_univ a, fun b _ => hsub b a⟩
    rw [hu, Finset.sum_singleton] at hg ⊢
    have hw : (mWeight a.val : ℝ) ≠ 0 := ne_of_gt (w_pos a)
    have hga : g a = 0 := (mul_eq_zero.mp hg).resolve_left hw
    rw [hga]
    simpa using nativeForm_nonneg 0 m g

/-- On a one-point `E_{0,m}` there is no nonzero centred function, so no finite
value is the gap. -/
lemma not_motzkinGapEq_of_subsingleton (m : ℕ) (hsub : ∀ a b : MotzkinState 0 m, a = b)
    (c : ℝ) : ¬ MotzkinGapEq m c := by
  rintro ⟨_, g, hg, ⟨C, hC⟩, _⟩
  have hu : (univ : Finset (MotzkinState 0 m)) = {C} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨mem_univ C, fun b _ => hsub b C⟩
  rw [hu, Finset.sum_singleton] at hg
  exact hC ((mul_eq_zero.mp hg).resolve_left (ne_of_gt (w_pos C)))

lemma subsingleton_zero : ∀ a b : MotzkinState 0 0, a = b :=
  fun _ _ => MotzkinState.ext (funext fun i => i.elim0)

/-- `E_{0,1}` is the single state `c = (1)`. -/
lemma subsingleton_one : ∀ a b : MotzkinState 0 1, a = b := by
  have key : ∀ a : MotzkinState 0 1, ((a.val 0 : Fin 3) : ℕ) = 1 := by
    intro a
    have hstep := mPartial_succ_of_lt 0 a.val (show 0 < 1 by norm_num)
    have hfin : mPartial 0 a.val (0 + 1) = 0 := a.final
    rw [hstep, mPartial_zero] at hfin
    have h0 : (⟨0, by norm_num⟩ : Fin 1) = 0 := rfl
    rw [h0] at hfin
    omega
  intro a b
  refine MotzkinState.ext (funext fun i => ?_)
  have hi : i = 0 := Subsingleton.elim i 0
  rw [hi]
  exact Fin.ext ((key a).trans (key b).symm)

/-- **The edge case `n = 2`.**  `gap(N_{0,1}) = +∞`, and the gap identity reads
`gap(L_2) = min{2, +∞} = 2`. -/
theorem gap_identity_two (c : ℝ) : DyckGapEq 2 c ↔ c = 2 := by
  rw [gap_identity 2 le_rfl c]
  have hP := motzkinPoincare_of_subsingleton 1 subsingleton_one c
  have hG := not_motzkinGapEq_of_subsingleton 1 subsingleton_one c
  constructor
  · rintro ⟨_, _, h | h⟩
    · exact_mod_cast h
    · exact absurd h hG
  · rintro rfl
    exact ⟨by norm_num, hP, Or.inl (by norm_num)⟩

/-! ## The conjecture `gap(L_n) = n` in Motzkin form -/

/-- For a single `n ≥ 2`: `gap(L_n) = n` iff `gap(N_{0,n−1}) ≥ n`. -/
theorem dyckGapEq_self_iff (n : ℕ) (hn : 2 ≤ n) :
    DyckGapEq n n ↔ MotzkinPoincare (n - 1) n := by
  constructor
  · intro h
    exact ((dyckPoincare_iff n hn n).1 h.1).2
  · intro hM
    exact ⟨(dyckPoincare_iff n hn n).2 ⟨le_rfl, hM⟩, gap_upper_exact n hn⟩

/-- **The conjecture in Motzkin form.**  `gap(L_n) = n` for all `n ≥ 2` iff
`gap(N_{0,m}) ≥ m + 1` for all `m ≥ 1`. -/
theorem conjecture_iff :
    (∀ n : ℕ, 2 ≤ n → DyckGapEq n n) ↔
      (∀ m : ℕ, 1 ≤ m → MotzkinPoincare m ((m : ℝ) + 1)) := by
  constructor
  · intro h m hm
    have := (dyckGapEq_self_iff (m + 1) (by omega)).1 (h (m + 1) (by omega))
    simpa using this
  · intro h n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine (dyckGapEq_self_iff (m + 1) hn).2 ?_
    have := h m (by omega)
    simpa using this

/-- **The conjecture in Motzkin form, with "for all `m`" as in the paper.**  The case `m = 0` is
vacuous (`E_{0,0}` is a single state). -/
theorem conjecture_iff_all :
    (∀ n : ℕ, 2 ≤ n → DyckGapEq n n) ↔ (∀ m : ℕ, MotzkinPoincare m ((m : ℝ) + 1)) := by
  rw [conjecture_iff]
  constructor
  · intro h m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact motzkinPoincare_of_subsingleton 0 subsingleton_zero _
    · exact h m hm
  · intro h m _
    exact h m

/-! ## The heat-bath route -/

/-- The `w`-weighted mean `E_μ g = Σ w g / Σ w` (`= Π_const g`). -/
noncomputable def wMean (m : ℕ) (g : MotzkinState 0 m → ℝ) : ℝ :=
  (∑ C, (mWeight C.val : ℝ) * g C) / (∑ C : MotzkinState 0 m, (mWeight C.val : ℝ))

/-- The weighted variance `⟨g, (I − Π_const) g⟩`, against the unnormalised
weights (so `Z_{0,m}` times the paper's `⟨g, (I − Π_const) g⟩_μ`, the same
factor as in `heatBathForm`). -/
noncomputable def wVar (m : ℕ) (g : MotzkinState 0 m → ℝ) : ℝ :=
  ∑ C, (mWeight C.val : ℝ) * (g C - wMean m g) ^ 2

/-- The operator inequality `Q_{0,m} ⪰ ((m+1)/4)(I − Π_const)`, as quadratic
forms on all of `L²(μ)`. -/
def HeatBathVariance (m : ℕ) : Prop :=
  ∀ g : MotzkinState 0 m → ℝ, ((m : ℝ) + 1) / 4 * wVar m g ≤ heatBathForm 0 m g

/-- **The heat-bath route.**  `Q_{0,m} ⪰ ((m+1)/4)(I − Π_const)` implies
`gap(N_{0,m}) ≥ m + 1`, via Lemma `lem:heatbath` `N_{0,m} ⪰ 4 Q_{0,m}`
(`nativeForm_ge_heatBath`). -/
theorem motzkinPoincare_of_heatBath (m : ℕ) (h : HeatBathVariance m) :
    MotzkinPoincare m ((m : ℝ) + 1) := by
  intro g hg
  have hmean : wMean m g = 0 := by simp [wMean, hg]
  have hv : wVar m g = ∑ C, (mWeight C.val : ℝ) * g C ^ 2 := by simp [wVar, hmean]
  have h1 := h g
  have h2 := nativeForm_ge_heatBath 0 m g
  rw [hv] at h1
  linarith

/-- **The heat-bath inequality implies the conjecture.**  If the heat-bath
inequality holds for all `m ≥ 1`, then `gap(L_n) = n` for all `n ≥ 2`. -/
theorem conjecture_of_heatBath (h : ∀ m : ℕ, 1 ≤ m → HeatBathVariance m) :
    ∀ n : ℕ, 2 ≤ n → DyckGapEq n n :=
  conjecture_iff.2 fun m hm => motzkinPoincare_of_heatBath m (h m hm)

end ExactGapRemark

end DyckCert
