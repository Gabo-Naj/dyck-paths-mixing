/-
The quadratic forms of paper
§"The all-cut lower bound", and the reverse–complement symmetry.

All forms are unnormalised (multiplied by `C_n = |D_n|`), as quadratic forms
in `f : DyckWordN n → ℝ`:

* `cores n`            : the deletion cores `T`, i.e. `(n−1)`-sets of positions.
* `clique n T`         : the deletion fibre `U_T = {T + a ∈ D_n}` (from `Cliques`).
* `addPos n T x`       : the added position `a` of `x = T + a` (0-indexed).
* `fibK n T k`         : the cut-restricted fibre `U_{T,k} = {T + a : a > k}`
  (paper positions are 1-indexed, so `a > k` reads `k ≤ addPos` here).
* `Dminus`, `Aminus`   : `C_n⟨f, D_- f⟩`, `C_n⟨f, A^- f⟩`.
* `Dplus`, `Aplus`     : the addition-fibre forms.  The reverse complement
  `rcDyck` maps the addition fibre `V_S` onto the deletion fibre `U_T` with
  `T = rev(Sᶜ)`, and `V_{S,k}` onto `U_{T, 2n−k}`; we therefore *define*
  `D_+ f := D_-(f ∘ rc)` and `A^+ f := A^-(f ∘ rc)` (the sum over cuts is
  invariant under `k ↦ 2n − k`).
* `Tform`              : `C_n⟨f, T f⟩ = ∑_k ∑_x (f − E[f | H_k])²`, exactly the
  right-hand side of `AllCutFrame`.
-/
import Dyckcert.SpectralGap.AllCut.VarAlg
namespace DyckCert
namespace AllCut

open Finset MatroidPoincare Cliques Marginals UpperAssembly

variable (n : ℕ)

/-- The deletion cores: all `(n−1)`-sets of positions. -/
def cores : Finset (Finset (Fin (2 * n))) :=
  (univ : Finset (Fin (2 * n))).powersetCard (n - 1)

/-- The added position of `x` over the core `T` (for `x ∈ U_T` this is the
unique element of `upSet x \ T`). -/
def addPos (T : Finset (Fin (2 * n))) (x : DyckWordN n) : ℕ :=
  ∑ i ∈ upSet n x \ T, (i : ℕ)

/-- The cut-restricted deletion fibre `U_{T,k}`: completions of `T` whose added
up-step lies in the suffix (positions `≥ k`, 0-indexed). -/
def fibK (T : Finset (Fin (2 * n))) (k : ℕ) : Finset (DyckWordN n) :=
  (clique n T).filter fun x => k ≤ addPos n T x

/-- `C_n ⟨f, D_- f⟩ = ∑_T V_{U_T}(f)`. -/
noncomputable def Dminus (f : DyckWordN n → ℝ) : ℝ :=
  ∑ T ∈ cores n, varSum (clique n T) f

/-- `C_n ⟨f, A^- f⟩ = ∑_{k=0}^{2n} ∑_T V_{U_{T,k}}(f)`. -/
noncomputable def Aminus (f : DyckWordN n → ℝ) : ℝ :=
  ∑ k ∈ range (2 * n + 1), ∑ T ∈ cores n, varSum (fibK n T k) f

/-- `C_n ⟨f, D_+ f⟩`, via the reverse complement (see the module docstring). -/
noncomputable def Dplus (f : DyckWordN n → ℝ) : ℝ :=
  Dminus n fun x => f (rcDyck n x)

/-- `C_n ⟨f, A^+ f⟩`, via the reverse complement (see the module docstring). -/
noncomputable def Aplus (f : DyckWordN n → ℝ) : ℝ :=
  Aminus n fun x => f (rcDyck n x)

/-- `C_n ⟨f, T f⟩ = ∑_{k=0}^{2n} ∑_x (f x − E[f | H_k](x))²`. -/
noncomputable def Tform (f : DyckWordN n → ℝ) : ℝ :=
  ∑ k ∈ range (2 * n + 1), ∑ x,
    (f x - condAvg n (fun y : DyckWordN n => height n y.1 k) f x) ^ 2

/-- Clone invariance (the sector `H_∅`). -/
def CloneInvariant (f : DyckWordN n → ℝ) : Prop :=
  ∀ j : Fin n, ∀ x : DyckWordN n, f (cloneMap n j x) = f x

lemma cloneInvariant_of_cloneSwap {n : ℕ} {g : DyckWordN n → ℝ}
    (h : ∀ j : Fin n, ∀ x : DyckWordN n, ∀ h : IsDyck n (cloneSwap n j x.1),
      g ⟨cloneSwap n j x.1, h⟩ = g x) : CloneInvariant n g :=
  fun j x => h j x (isDyck_cloneSwap' n j x.1 x.2)

/-! ## Reverse–complement symmetry -/

variable {n}

lemma dirich_rc (f : DyckWordN n → ℝ) :
    dirich n (fun x => f (rcDyck n x)) = dirich n f := by
  unfold dirich
  have h := sum_sum_rcDyck n
    (fun x y => if Adj n x y then (f x - f y) ^ 2 / 2 else 0)
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  exact if_congr (adj_rcDyck n x y) rfl rfl

lemma varSum_univ_rc (f : DyckWordN n → ℝ) :
    varSum univ (fun x => f (rcDyck n x)) = varSum univ f := by
  unfold varSum
  rw [sum_rcDyck n f]
  exact sum_rcDyck n (fun z => (f z - (∑ w, f w) / (univ : Finset (DyckWordN n)).card) ^ 2)

/-- Reversal conjugates the clone transposition of block `j` into the one of
block `n − 2 − j`. -/
lemma clonePos_rev (j : Fin n) (hj : 2 * (j : ℕ) + 2 < 2 * n) (i : Fin (2 * n)) :
    clonePos n j (Fin.rev i)
      = Fin.rev (clonePos n ⟨n - 2 - j, by omega⟩ i) := by
  have hj' : 2 * (n - 2 - (j : ℕ)) + 2 < 2 * n := by omega
  rw [clonePos_of_lt j hj, clonePos_of_lt ⟨n - 2 - j, by omega⟩ hj']
  simp only [Equiv.swap_apply_def, Fin.ext_iff, Fin.val_rev]
  have hi := i.isLt
  split_ifs <;> simp_all [Fin.val_rev] <;> omega

lemma rcDyck_cloneMap (j : Fin n) (hj : 2 * (j : ℕ) + 2 < 2 * n) (x : DyckWordN n) :
    rcDyck n (cloneMap n j x) = cloneMap n ⟨n - 2 - j, by omega⟩ (rcDyck n x) := by
  apply Subtype.ext
  funext i
  simp only [rcDyck, cloneMap_val, cloneSwap_eq_comp, rcWord, Function.comp_apply]
  rw [clonePos_rev j hj]

lemma cloneInvariant_rc {f : DyckWordN n → ℝ} (hf : CloneInvariant n f) :
    CloneInvariant n (fun x => f (rcDyck n x)) := by
  intro j x
  by_cases hj : 2 * (j : ℕ) + 2 < 2 * n
  · simp only
    rw [rcDyck_cloneMap j hj, hf]
  · have : cloneMap n j x = x := Subtype.ext (cloneSwap_of_not j hj x.1)
    simp only [this]

end AllCut
end DyckCert
