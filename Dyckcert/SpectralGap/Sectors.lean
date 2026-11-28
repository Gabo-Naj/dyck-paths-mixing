/-
Reduction of the spectral-gap problem to the clone-invariant sector
(paper §`app:sectors`: the decomposition `eq:sectors` and Lemma `lem:sectors`).

We use ONE clone involution at a time: each `cloneSwap n j` is realised as a
graph automorphism `cloneMap n j` of the legal-transposition graph, the
two-term (even/odd) splitting at that single involution is shown to be
orthogonal both for the `ℓ²` norm and for the Dirichlet form, and the
resulting inequality is iterated over `j = 0, …, n−1`.  The full
`2^(n−1)`-fold isotypic decomposition is never needed.
-/
import Dyckcert.SpectralGap.OddSector
namespace DyckCert

open Finset

variable {n : ℕ}

/-! ## The clone involution as a permutation of positions -/

/-- The transposition of `Fin (2n)` underlying `cloneSwap n j` (the identity in
the degenerate case `j = n − 1`). -/
def clonePos (n : ℕ) (j : Fin n) : Equiv.Perm (Fin (2 * n)) :=
  if h : 2 * (j : ℕ) + 2 < 2 * n then
    Equiv.swap ⟨2 * (j : ℕ) + 1, by omega⟩ ⟨2 * (j : ℕ) + 2, h⟩
  else Equiv.refl _

@[simp] lemma clonePos_symm (n : ℕ) (j : Fin n) :
    (clonePos n j).symm = clonePos n j := by
  unfold clonePos
  split <;> simp

@[simp] lemma clonePos_apply_self (n : ℕ) (j : Fin n) (m : Fin (2 * n)) :
    clonePos n j (clonePos n j m) = m := by
  have h := (clonePos n j).symm_apply_apply m
  rwa [clonePos_symm] at h

/-- `cloneSwap` is precomposition with `clonePos`. -/
lemma cloneSwap_eq_comp (n : ℕ) (j : Fin n) (w : Fin (2 * n) → Bool) :
    cloneSwap n j w = w ∘ clonePos n j := by
  unfold cloneSwap clonePos
  split <;> rfl

/-- The clone involution preserves the Dyck property, degenerate index
included. -/
lemma isDyck_cloneSwap' (n : ℕ) (j : Fin n) (w : Fin (2 * n) → Bool)
    (hw : IsDyck n w) : IsDyck n (cloneSwap n j w) := by
  by_cases hj : 2 * (j : ℕ) + 2 < 2 * n
  · exact isDyck_cloneSwap j hj w hw
  · rw [cloneSwap_of_not j hj]; exact hw

/-- `cloneSwap` is an involution on raw words. -/
lemma cloneSwap_cloneSwap (n : ℕ) (j : Fin n) (w : Fin (2 * n) → Bool) :
    cloneSwap n j (cloneSwap n j w) = w := by
  rw [cloneSwap_eq_comp, cloneSwap_eq_comp]
  funext m
  simp only [Function.comp_apply]
  rw [clonePos_apply_self]

/-- **Conjugating a transposition by the clone swap is again a transposition.**
This is the algebraic heart of the automorphism property. -/
lemma cloneSwap_swapWord (n : ℕ) (j : Fin n) (w : Fin (2 * n) → Bool)
    (i k : Fin (2 * n)) :
    cloneSwap n j (swapWord n w i k)
      = swapWord n (cloneSwap n j w) (clonePos n j i) (clonePos n j k) := by
  funext m
  simp only [cloneSwap_eq_comp, swapWord, Function.comp_apply]
  congr 1
  rw [Equiv.swap_apply_apply (clonePos n j) i k]
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, clonePos_symm,
    clonePos_apply_self]

/-! ## The clone involution as a map of states -/

/-- `τ_j` acting on Dyck words of semilength `n`. -/
def cloneMap (n : ℕ) (j : Fin n) (x : DyckWordN n) : DyckWordN n :=
  ⟨cloneSwap n j x.1, isDyck_cloneSwap' n j x.1 x.2⟩

@[simp] lemma cloneMap_val (n : ℕ) (j : Fin n) (x : DyckWordN n) :
    (cloneMap n j x).1 = cloneSwap n j x.1 := rfl

lemma cloneMap_involutive (n : ℕ) (j : Fin n) :
    Function.Involutive (cloneMap n j) := fun x =>
  Subtype.ext (cloneSwap_cloneSwap n j x.1)

lemma cloneMap_cloneMap (n : ℕ) (j : Fin n) (x : DyckWordN n) :
    cloneMap n j (cloneMap n j x) = x := cloneMap_involutive n j x

/-- `τ_j` as an equivalence, for reindexing sums. -/
def cloneEquiv (n : ℕ) (j : Fin n) : DyckWordN n ≃ DyckWordN n :=
  (cloneMap_involutive n j).toPerm _

@[simp] lemma cloneEquiv_apply (n : ℕ) (j : Fin n) (x : DyckWordN n) :
    cloneEquiv n j x = cloneMap n j x := rfl

/-! ## `τ_j` is an automorphism of the legal-transposition graph -/

/-- Adjacency, rephrased purely in terms of words. -/
lemma adj_iff {n : ℕ} (x y : DyckWordN n) :
    Adj n x y ↔ x ≠ y ∧ ∃ i k : Fin (2 * n), i < k ∧ y.1 = swapWord n x.1 i k := by
  constructor
  · intro h
    exact ⟨h.1, adj_swapWord h⟩
  · rintro ⟨hne, i, k, hik, hy⟩
    have hd : IsDyck n (swapWord n x.1 i k) := by rw [← hy]; exact y.2
    exact ⟨hne, i, k, hik, by rw [step_eq_of_legal x i k hd]; exact (Subtype.ext hy).symm⟩

/-- One direction of the automorphism property. -/
lemma adj_cloneMap_of {n : ℕ} (j : Fin n) {x y : DyckWordN n} (h : Adj n x y) :
    Adj n (cloneMap n j x) (cloneMap n j y) := by
  obtain ⟨hne, i, k, hik, hy⟩ := (adj_iff x y).mp h
  have hne' : cloneMap n j x ≠ cloneMap n j y := fun he =>
    hne ((cloneMap_involutive n j).injective he)
  have hval : (cloneMap n j y).1
      = swapWord n (cloneMap n j x).1 (clonePos n j i) (clonePos n j k) := by
    show cloneSwap n j y.1 = _
    rw [hy]
    exact cloneSwap_swapWord n j x.1 i k
  rcases lt_trichotomy (clonePos n j i) (clonePos n j k) with hlt | heq | hgt
  · exact (adj_iff _ _).mpr ⟨hne', _, _, hlt, hval⟩
  · exact absurd ((clonePos n j).injective heq) (ne_of_lt hik)
  · exact (adj_iff _ _).mpr ⟨hne', _, _, hgt, by rw [hval, swapWord_comm]⟩

/-- **`τ_j` is a graph automorphism** of the legal-transposition graph. -/
theorem adj_cloneMap {n : ℕ} (j : Fin n) (x y : DyckWordN n) :
    Adj n x y ↔ Adj n (cloneMap n j x) (cloneMap n j y) := by
  refine ⟨adj_cloneMap_of j, fun h => ?_⟩
  have h2 := adj_cloneMap_of j h
  rwa [cloneMap_involutive n j x, cloneMap_involutive n j y] at h2

/-! ## The two quadratic forms -/

/-- The Dirichlet form `E(f)` of the unnormalized Laplacian. -/
noncomputable def dirich (n : ℕ) (f : DyckWordN n → ℝ) : ℝ :=
  ∑ x, ∑ y, if Adj n x y then (f x - f y) ^ 2 / 2 else 0

/-- The squared `ℓ²`-norm `N(f)`. -/
def nrm2 (n : ℕ) (f : DyckWordN n → ℝ) : ℝ := ∑ x, f x ^ 2

lemma nrm2_nonneg (n : ℕ) (f : DyckWordN n → ℝ) : 0 ≤ nrm2 n f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-! ## Reindexing along `τ_j` -/

lemma sum_cloneMap {n : ℕ} (j : Fin n) (g : DyckWordN n → ℝ) :
    ∑ x, g (cloneMap n j x) = ∑ x, g x :=
  Equiv.sum_comp (cloneEquiv n j) g

lemma sum_sum_cloneMap {n : ℕ} (j : Fin n) (F : DyckWordN n → DyckWordN n → ℝ) :
    ∑ x, ∑ y, F (cloneMap n j x) (cloneMap n j y) = ∑ x, ∑ y, F x y := by
  have h1 : ∑ x, ∑ y, F (cloneMap n j x) (cloneMap n j y)
      = ∑ x, (fun u => ∑ y, F u (cloneMap n j y)) (cloneMap n j x) := rfl
  rw [h1, sum_cloneMap j (fun u => ∑ y, F u (cloneMap n j y))]
  exact Finset.sum_congr rfl fun u _ => sum_cloneMap j (F u)

/-! ## The two-term splitting at a single involution -/

/-- Even part of `f` under `τ_j`. -/
noncomputable def fPlus (n : ℕ) (j : Fin n) (f : DyckWordN n → ℝ) : DyckWordN n → ℝ :=
  fun x => (f x + f (cloneMap n j x)) / 2

/-- Odd part of `f` under `τ_j`. -/
noncomputable def fMinus (n : ℕ) (j : Fin n) (f : DyckWordN n → ℝ) : DyckWordN n → ℝ :=
  fun x => (f x - f (cloneMap n j x)) / 2

/-- `f = f⁺ + f⁻`. -/
lemma fPlus_add_fMinus {n : ℕ} (j : Fin n) (f : DyckWordN n → ℝ) (x : DyckWordN n) :
    fPlus n j f x + fMinus n j f x = f x := by
  simp only [fPlus, fMinus]; ring

/-- `f⁺` is `τ_j`-invariant. -/
lemma fPlus_inv {n : ℕ} (j : Fin n) (f : DyckWordN n → ℝ) (x : DyckWordN n) :
    fPlus n j f (cloneMap n j x) = fPlus n j f x := by
  simp only [fPlus, cloneMap_involutive n j x]
  ring

/-- `f⁻` is `τ_j`-odd. -/
lemma fMinus_odd {n : ℕ} (j : Fin n) (f : DyckWordN n → ℝ) (x : DyckWordN n) :
    fMinus n j f (cloneMap n j x) = - fMinus n j f x := by
  simp only [fMinus, cloneMap_involutive n j x]
  ring

/-- **Orthogonality of the splitting for the `ℓ²`-norm.** -/
theorem nrm2_split {n : ℕ} (j : Fin n) (f : DyckWordN n → ℝ) :
    nrm2 n f = nrm2 n (fPlus n j f) + nrm2 n (fMinus n j f) := by
  have hre : ∑ x, f (cloneMap n j x) ^ 2 = ∑ x, f x ^ 2 :=
    sum_cloneMap j (fun u => f u ^ 2)
  have hpt : ∀ x : DyckWordN n,
      fPlus n j f x ^ 2 + fMinus n j f x ^ 2
        = f x ^ 2 / 2 + f (cloneMap n j x) ^ 2 / 2 := by
    intro x; simp only [fPlus, fMinus]; ring
  simp only [nrm2, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_add_distrib,
    ← Finset.sum_div, ← Finset.sum_div, hre]
  ring

/-- **Orthogonality of the splitting for the Dirichlet form.**  This is where
the graph-automorphism property of `τ_j` is used: reindexing the double sum by
`(x,y) ↦ (τ_j x, τ_j y)` kills the cross term. -/
theorem dirich_split {n : ℕ} (j : Fin n) (f : DyckWordN n → ℝ) :
    dirich n f = dirich n (fPlus n j f) + dirich n (fMinus n j f) := by
  classical
  -- the reindexed copy of the Dirichlet form
  have hB : ∑ x : DyckWordN n, ∑ y : DyckWordN n,
      (if Adj n x y then (f (cloneMap n j x) - f (cloneMap n j y)) ^ 2 / 2 else 0)
      = dirich n f := by
    have h1 : ∀ x y : DyckWordN n,
        (if Adj n x y then (f (cloneMap n j x) - f (cloneMap n j y)) ^ 2 / 2 else 0)
        = (if Adj n (cloneMap n j x) (cloneMap n j y) then
            (f (cloneMap n j x) - f (cloneMap n j y)) ^ 2 / 2 else 0) := by
      intro x y
      by_cases h : Adj n x y
      · rw [if_pos h, if_pos ((adj_cloneMap j x y).mp h)]
      · rw [if_neg h, if_neg (fun hc => h ((adj_cloneMap j x y).mpr hc))]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => h1 x y]
    exact sum_sum_cloneMap j (fun u v => if Adj n u v then (f u - f v) ^ 2 / 2 else 0)
  -- the pointwise parallelogram identity
  have hpt : ∀ x y : DyckWordN n,
      (if Adj n x y then (fPlus n j f x - fPlus n j f y) ^ 2 / 2 else 0)
      + (if Adj n x y then (fMinus n j f x - fMinus n j f y) ^ 2 / 2 else 0)
      = (if Adj n x y then (f x - f y) ^ 2 / 2 else 0) / 2
        + (if Adj n x y then
            (f (cloneMap n j x) - f (cloneMap n j y)) ^ 2 / 2 else 0) / 2 := by
    intro x y
    by_cases h : Adj n x y
    · simp only [if_pos h, fPlus, fMinus]; ring
    · simp only [if_neg h]; ring
  have step1 : ∀ x : DyckWordN n,
      (∑ y, if Adj n x y then (fPlus n j f x - fPlus n j f y) ^ 2 / 2 else 0)
      + (∑ y, if Adj n x y then (fMinus n j f x - fMinus n j f y) ^ 2 / 2 else 0)
      = (∑ y, if Adj n x y then (f x - f y) ^ 2 / 2 else 0) / 2
        + (∑ y, if Adj n x y then
            (f (cloneMap n j x) - f (cloneMap n j y)) ^ 2 / 2 else 0) / 2 := by
    intro x
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun y _ => hpt x y),
      Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
  have hmain : dirich n (fPlus n j f) + dirich n (fMinus n j f)
      = (dirich n f) / 2
        + (∑ x : DyckWordN n, ∑ y : DyckWordN n,
            if Adj n x y then
              (f (cloneMap n j x) - f (cloneMap n j y)) ^ 2 / 2 else 0) / 2 := by
    simp only [dirich]
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun x _ => step1 x),
      Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
  rw [hmain, hB]
  ring

/-! ## The odd-sector bound, in the language of `nrm2` / `dirich` -/

/-- Restatement of `oddSector_bound`: a function odd under a single clone
involution has `E(g) ≥ n · N(g)`. -/
lemma oddSector_le {n : ℕ} (hn : 2 ≤ n) (j : Fin n) (g : DyckWordN n → ℝ)
    (hodd : ∀ x : DyckWordN n, g (cloneMap n j x) = - g x) :
    (n : ℝ) * nrm2 n g ≤ dirich n g := by
  simp only [nrm2, dirich]
  refine oddSector_bound n hn j g ?_
  intro x h
  have he : (⟨cloneSwap n j x.1, h⟩ : DyckWordN n) = cloneMap n j x := Subtype.ext rfl
  rw [he]
  exact hodd x

/-! ## The iterated even projection -/

/-- `PinvN n m f` is `f` with the even part taken successively at the clone
involutions `τ_0, …, τ_{m-1}`. -/
noncomputable def PinvN (n : ℕ) : ℕ → (DyckWordN n → ℝ) → (DyckWordN n → ℝ)
  | 0, f => f
  | (m + 1), f => if h : m < n then fPlus n ⟨m, h⟩ (PinvN n m f) else PinvN n m f

@[simp] lemma PinvN_zero (n : ℕ) (f : DyckWordN n → ℝ) : PinvN n 0 f = f := rfl

lemma PinvN_succ_of_lt {n : ℕ} (m : ℕ) (h : m < n) (f : DyckWordN n → ℝ) :
    PinvN n (m + 1) f = fPlus n ⟨m, h⟩ (PinvN n m f) := by
  simp only [PinvN, dif_pos h]

lemma PinvN_succ_of_not_lt {n : ℕ} (m : ℕ) (h : ¬ m < n) (f : DyckWordN n → ℝ) :
    PinvN n (m + 1) f = PinvN n m f := by
  simp only [PinvN, dif_neg h]

/-- The fully clone-averaged part of `f`. -/
noncomputable def Pinv (n : ℕ) (f : DyckWordN n → ℝ) : DyckWordN n → ℝ :=
  PinvN n n f

/-- **The induction.**  Averaging over one clone involution at a time, each
step pays for the odd part through `oddSector_bound`. -/
theorem pinvN_dirich_le {n : ℕ} (hn : 2 ≤ n) (f : DyckWordN n → ℝ) (m : ℕ) :
    (n : ℝ) * (nrm2 n f - nrm2 n (PinvN n m f)) + dirich n (PinvN n m f)
      ≤ dirich n f := by
  induction m with
  | zero => simp only [PinvN_zero, sub_self, mul_zero, zero_add]; exact le_rfl
  | succ m ih =>
    by_cases h : m < n
    · set j : Fin n := ⟨m, h⟩ with hj
      set g : DyckWordN n → ℝ := PinvN n m f with hg
      have hsucc : PinvN n (m + 1) f = fPlus n j g := PinvN_succ_of_lt m h f
      have hN : nrm2 n g = nrm2 n (fPlus n j g) + nrm2 n (fMinus n j g) :=
        nrm2_split j g
      have hE : dirich n g = dirich n (fPlus n j g) + dirich n (fMinus n j g) :=
        dirich_split j g
      have hodd : (n : ℝ) * nrm2 n (fMinus n j g) ≤ dirich n (fMinus n j g) :=
        oddSector_le hn j _ (fun x => fMinus_odd j g x)
      rw [hsucc]
      have hexp : (n : ℝ) * (nrm2 n f - nrm2 n (fPlus n j g))
          = (n : ℝ) * (nrm2 n f - nrm2 n g) + (n : ℝ) * nrm2 n (fMinus n j g) := by
        rw [hN]; ring
      rw [hexp]
      linarith [ih]
    · rw [PinvN_succ_of_not_lt m h f]
      exact ih

/-! ## Distinct clone involutions commute -/

lemma clonePos_of_lt {n : ℕ} (j : Fin n) (h : 2 * (j : ℕ) + 2 < 2 * n) :
    clonePos n j = Equiv.swap ⟨2 * (j : ℕ) + 1, by omega⟩ ⟨2 * (j : ℕ) + 2, h⟩ :=
  dif_pos h

lemma clonePos_of_not_lt {n : ℕ} (j : Fin n) (h : ¬ 2 * (j : ℕ) + 2 < 2 * n) :
    clonePos n j = Equiv.refl _ := dif_neg h

lemma clonePos_comm {n : ℕ} (i j : Fin n) (m : Fin (2 * n)) :
    clonePos n i (clonePos n j m) = clonePos n j (clonePos n i m) := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  have hv : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
  by_cases hi : 2 * (i : ℕ) + 2 < 2 * n
  · by_cases hj : 2 * (j : ℕ) + 2 < 2 * n
    · rw [clonePos_of_lt i hi, clonePos_of_lt j hj]
      set a : Fin (2 * n) := ⟨2 * (i : ℕ) + 1, by omega⟩ with ha
      set b : Fin (2 * n) := ⟨2 * (i : ℕ) + 2, hi⟩ with hb
      set c : Fin (2 * n) := ⟨2 * (j : ℕ) + 1, by omega⟩ with hc
      set d : Fin (2 * n) := ⟨2 * (j : ℕ) + 2, hj⟩ with hd
      have hac : a ≠ c := fun h => by
        have := congrArg (fun z : Fin (2 * n) => (z : ℕ)) h; simp [ha, hc] at this; omega
      have had : a ≠ d := fun h => by
        have := congrArg (fun z : Fin (2 * n) => (z : ℕ)) h; simp [ha, hd] at this; omega
      have hbc : b ≠ c := fun h => by
        have := congrArg (fun z : Fin (2 * n) => (z : ℕ)) h; simp [hb, hc] at this; omega
      have hbd : b ≠ d := fun h => by
        have := congrArg (fun z : Fin (2 * n) => (z : ℕ)) h; simp [hb, hd] at this; omega
      have hdisj : Equiv.Perm.Disjoint (Equiv.swap a b) (Equiv.swap c d) := by
        intro x
        by_cases hxa : x = a
        · exact Or.inr (Equiv.swap_apply_of_ne_of_ne (hxa ▸ hac) (hxa ▸ had))
        · by_cases hxb : x = b
          · exact Or.inr (Equiv.swap_apply_of_ne_of_ne (hxb ▸ hbc) (hxb ▸ hbd))
          · exact Or.inl (Equiv.swap_apply_of_ne_of_ne hxa hxb)
      have hcomm := hdisj.commute
      have h2 := congrArg (fun p : Equiv.Perm (Fin (2 * n)) => p m) hcomm
      simpa [Equiv.Perm.mul_apply] using h2
    · rw [clonePos_of_not_lt j hj]; rfl
  · rw [clonePos_of_not_lt i hi]; rfl

lemma cloneMap_comm {n : ℕ} (i j : Fin n) (x : DyckWordN n) :
    cloneMap n i (cloneMap n j x) = cloneMap n j (cloneMap n i x) := by
  refine Subtype.ext ?_
  show cloneSwap n i (cloneSwap n j x.1) = cloneSwap n j (cloneSwap n i x.1)
  simp only [cloneSwap_eq_comp]
  funext m
  simp only [Function.comp_apply]
  rw [clonePos_comm j i m]

/-! ## `Pinv` is clone-invariant -/

lemma pinvN_invariant {n : ℕ} (f : DyckWordN n → ℝ) (m : ℕ) :
    ∀ i : Fin n, (i : ℕ) < m → ∀ x : DyckWordN n,
      PinvN n m f (cloneMap n i x) = PinvN n m f x := by
  induction m with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    intro i hi x
    by_cases h : m < n
    · rw [PinvN_succ_of_lt m h f]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with heq | hlt
      · rw [show i = (⟨m, h⟩ : Fin n) from Fin.ext heq]
        exact fPlus_inv _ _ x
      · simp only [fPlus]
        rw [ih i hlt x, cloneMap_comm ⟨m, h⟩ i x, ih i hlt (cloneMap n ⟨m, h⟩ x)]
    · rw [PinvN_succ_of_not_lt m h f]
      exact ih i (by have := i.isLt; omega) x

/-- **The fully averaged part is invariant under every clone involution.** -/
theorem pinv_invariant {n : ℕ} (f : DyckWordN n → ℝ) (i : Fin n) (x : DyckWordN n) :
    Pinv n f (cloneMap n i x) = Pinv n f x :=
  pinvN_invariant f n i i.isLt x

/-- Clone-invariant functions are fixed by the averaging. -/
lemma pinvN_of_invariant {n : ℕ} (v : DyckWordN n → ℝ) (m : ℕ)
    (hv : ∀ i : Fin n, (i : ℕ) < m → ∀ x : DyckWordN n,
      v (cloneMap n i x) = v x) : PinvN n m v = v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hv' : ∀ i : Fin n, (i : ℕ) < m → ∀ x : DyckWordN n,
        v (cloneMap n i x) = v x := fun i hi => hv i (by omega)
    by_cases h : m < n
    · rw [PinvN_succ_of_lt m h v, ih hv']
      funext x
      simp only [fPlus, hv ⟨m, h⟩ (by simpa using h) x]
      ring
    · rw [PinvN_succ_of_not_lt m h v]
      exact ih hv'

/-- **Idempotence** of the averaging operator. -/
theorem pinvN_idem {n : ℕ} (f : DyckWordN n → ℝ) (m : ℕ) :
    PinvN n m (PinvN n m f) = PinvN n m f :=
  pinvN_of_invariant _ m (pinvN_invariant f m)

/-! ## Self-adjointness of the averaging operator -/

lemma fPlus_comm {n : ℕ} (i j : Fin n) (f : DyckWordN n → ℝ) :
    fPlus n i (fPlus n j f) = fPlus n j (fPlus n i f) := by
  funext x
  simp only [fPlus]
  rw [cloneMap_comm j i x]
  ring

lemma pinvN_fPlus_comm {n : ℕ} (j : Fin n) (f : DyckWordN n → ℝ) (m : ℕ) :
    PinvN n m (fPlus n j f) = fPlus n j (PinvN n m f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases h : m < n
    · rw [PinvN_succ_of_lt m h, PinvN_succ_of_lt m h, ih, fPlus_comm]
    · rw [PinvN_succ_of_not_lt m h, PinvN_succ_of_not_lt m h, ih]

lemma inner_fPlus {n : ℕ} (j : Fin n) (u v : DyckWordN n → ℝ) :
    ∑ x, u x * fPlus n j v x = ∑ x, fPlus n j u x * v x := by
  have hre : ∑ x, u x * v (cloneMap n j x) = ∑ x, u (cloneMap n j x) * v x := by
    have h : ∑ x : DyckWordN n,
        u (cloneMap n j x) * v (cloneMap n j (cloneMap n j x))
        = ∑ x, u x * v (cloneMap n j x) :=
      sum_cloneMap j (fun w => u w * v (cloneMap n j w))
    simp only [cloneMap_cloneMap] at h
    exact h.symm
  have e1 : ∀ x : DyckWordN n, u x * fPlus n j v x
      = u x * v x / 2 + u x * v (cloneMap n j x) / 2 := by
    intro x; simp only [fPlus]; ring
  have e2 : ∀ x : DyckWordN n, fPlus n j u x * v x
      = u x * v x / 2 + u (cloneMap n j x) * v x / 2 := by
    intro x; simp only [fPlus]; ring
  rw [Finset.sum_congr rfl (fun x _ => e1 x), Finset.sum_congr rfl (fun x _ => e2 x),
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_div, ← Finset.sum_div, hre]

/-- **The averaging operator is self-adjoint.** -/
theorem inner_pinvN {n : ℕ} (m : ℕ) : ∀ u v : DyckWordN n → ℝ,
    ∑ x, u x * PinvN n m v x = ∑ x, PinvN n m u x * v x := by
  induction m with
  | zero => intro u v; rfl
  | succ m ih =>
    intro u v
    by_cases h : m < n
    · rw [PinvN_succ_of_lt m h v, PinvN_succ_of_lt m h u,
        inner_fPlus ⟨m, h⟩ u (PinvN n m v), ih (fPlus n ⟨m, h⟩ u) v,
        pinvN_fPlus_comm ⟨m, h⟩ u m]
    · rw [PinvN_succ_of_not_lt m h v, PinvN_succ_of_not_lt m h u]
      exact ih u v

/-! ## Consequences: mean preservation and exact orthogonality -/

lemma sum_pinvN {n : ℕ} (f : DyckWordN n → ℝ) (m : ℕ) :
    ∑ x, PinvN n m f x = ∑ x, f x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases h : m < n
    · rw [PinvN_succ_of_lt m h f]
      have e : ∀ x : DyckWordN n, fPlus n ⟨m, h⟩ (PinvN n m f) x
          = PinvN n m f x / 2 + PinvN n m f (cloneMap n ⟨m, h⟩ x) / 2 := by
        intro x; simp only [fPlus]; ring
      rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_add_distrib,
        ← Finset.sum_div, ← Finset.sum_div, sum_cloneMap ⟨m, h⟩ (PinvN n m f), ih]
      ring
    · rw [PinvN_succ_of_not_lt m h f]; exact ih

/-- **Exact orthogonality**: `N(f − P f) = N(f) − N(P f)`, obtained from
self-adjointness plus idempotence of the averaging operator. -/
theorem nrm2_sub_pinvN {n : ℕ} (f : DyckWordN n → ℝ) (m : ℕ) :
    nrm2 n (fun x => f x - PinvN n m f x) = nrm2 n f - nrm2 n (PinvN n m f) := by
  have hidem : PinvN n m (PinvN n m f) = PinvN n m f := pinvN_idem f m
  have hinner : ∑ x, f x * PinvN n m f x
      = ∑ x, PinvN n m f x * PinvN n m f x := by
    have h := inner_pinvN m f (PinvN n m f)
    rwa [hidem] at h
  have hpt : ∀ x : DyckWordN n, (f x - PinvN n m f x) ^ 2
      = f x ^ 2 - 2 * (f x * PinvN n m f x)
        + PinvN n m f x * PinvN n m f x := by
    intro x; ring
  have hsq : ∑ x : DyckWordN n, PinvN n m f x * PinvN n m f x
      = ∑ x, PinvN n m f x ^ 2 := Finset.sum_congr rfl fun x _ => by ring
  simp only [nrm2]
  rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hinner, hsq]
  ring

/-! ## The main reduction -/

/-- **Reduction to the clone-invariant sector.**  Every `f` is split as
`f = (f − P f) + P f` with `P f` invariant under every clone involution; the
non-invariant part is charged to the Dirichlet form at rate `n`. -/
theorem sector_reduction {n : ℕ} (hn : 2 ≤ n) (f : DyckWordN n → ℝ) :
    (n : ℝ) * nrm2 n (fun x => f x - Pinv n f x) + dirich n (Pinv n f)
      ≤ dirich n f := by
  simp only [Pinv]
  rw [nrm2_sub_pinvN f n]
  exact pinvN_dirich_le hn f n

/-- The same inequality with all sums written out. -/
theorem sector_reduction' {n : ℕ} (hn : 2 ≤ n) (f : DyckWordN n → ℝ) :
    (n : ℝ) * (∑ x, (f x - Pinv n f x) ^ 2)
      + (∑ x, ∑ y, if Adj n x y then (Pinv n f x - Pinv n f y) ^ 2 / 2 else 0)
      ≤ ∑ x, ∑ y, if Adj n x y then (f x - f y) ^ 2 / 2 else 0 :=
  sector_reduction hn f

/-- `P` preserves the mean, so it preserves the hypothesis `∑ f = 0`. -/
theorem sum_pinv {n : ℕ} (f : DyckWordN n → ℝ) :
    ∑ x, Pinv n f x = ∑ x, f x := sum_pinvN f n

/-- `P f` satisfies the clone-invariance hypothesis of `gap_of_invariant_sector`
verbatim. -/
theorem pinv_cloneSwap_invariant {n : ℕ} (f : DyckWordN n → ℝ) :
    ∀ j : Fin n, ∀ x : DyckWordN n, ∀ h : IsDyck n (cloneSwap n j x.1),
      Pinv n f ⟨cloneSwap n j x.1, h⟩ = Pinv n f x := by
  intro j x h
  have he : (⟨cloneSwap n j x.1, h⟩ : DyckWordN n) = cloneMap n j x := Subtype.ext rfl
  rw [he]
  exact pinv_invariant f j x

/-- **It suffices to bound `E` on clone-invariant functions.**  Any Poincaré
constant `c ≤ n` valid on the clone-invariant sector is valid globally.
(The invariant-sector bound is the hypothesis `hsec`.) -/
theorem gap_of_invariant_sector {n : ℕ} (hn : 2 ≤ n) (c : ℝ) (hc0 : 0 ≤ c)
    (hcn : c ≤ n)
    (hsec : ∀ g : DyckWordN n → ℝ, (∑ x, g x) = 0 →
      (∀ j : Fin n, ∀ x : DyckWordN n, ∀ h : IsDyck n (cloneSwap n j x.1),
        g ⟨cloneSwap n j x.1, h⟩ = g x) →
      c * nrm2 n g ≤ dirich n g)
    (f : DyckWordN n → ℝ) (h0 : (∑ x, f x) = 0) :
    c * nrm2 n f ≤ dirich n f := by
  have hg0 : (∑ x, Pinv n f x) = 0 := by rw [sum_pinv f]; exact h0
  have hginv := pinv_cloneSwap_invariant f
  have hsecf := hsec (Pinv n f) hg0 hginv
  have hmain := sector_reduction hn f
  have hortho : nrm2 n (fun x => f x - Pinv n f x)
      = nrm2 n f - nrm2 n (Pinv n f) := nrm2_sub_pinvN f n
  have hnn : 0 ≤ nrm2 n f - nrm2 n (Pinv n f) := by
    rw [← hortho]; exact nrm2_nonneg n _
  have hstep : c * (nrm2 n f - nrm2 n (Pinv n f))
      ≤ (n : ℝ) * (nrm2 n f - nrm2 n (Pinv n f)) :=
    mul_le_mul_of_nonneg_right hcn hnn
  rw [hortho] at hmain
  linarith

end DyckCert
