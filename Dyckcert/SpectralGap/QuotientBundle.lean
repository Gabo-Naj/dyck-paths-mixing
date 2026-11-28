import Dyckcert.SpectralGap.ExactGapRemark
import Dyckcert.Setup.Laplacian

/-!
# Paper eq. `(eq:quotient)`, bundled: `L_n|_{H_∅} ≅ 𝒩_{0,n−1}`

Conventions (paper §`app:sectors`, "Clone sectors and the invariant quotient").
* `H_∅` is the fully clone-invariant sector: functions `f : D_n → ℝ` even under every clone
  involution (`CloneInv n f`; equivalently `SectorDec.InSector ∅ f`, see
  `cloneInv_iff_inSector_empty`). As a subspace: `cloneInvSub n`.
* `occState n hn x ∈ E_{0,n−1}` (`MotzkinState 0 (n−1)`) is the occupancy vector of the `n − 1`
  interior clone blocks of `x` (the forced first `U` and last `D` deleted).
* `mWeight c = w(c) = ∏ binom(2, c_i)`; `Z = ∑_c w(c)` and `μ(c) = w(c)/Z` (`muInner`).
* `L²(π)` has inner product `piInner n f g = (1/M) ∑_x f x g x`, `M = |D_n| = C_n`.
* `nativeForm 0 (n−1) g = ∑_c w(c) · ½ ∑_{i,j legal} c_i(2 − c_j)(g c − g(c − e_i + e_j))²` is
  the native exchange form against the *unnormalised* weights `w`, so the paper's
  `𝒩_{0,n−1}(g)` (against `μ = w/Z`) is `nativeForm 0 (n−1) g / Z`; likewise
  `⟨f, L_n f⟩_π = dirich n f / M`.
-/

namespace DyckCert
namespace QuotientBundle

open Finset ExactGapRemark

variable (n : ℕ)

/-- The clone-invariant sector `H_∅` as a linear subspace of `ℝ^{D_n}`. -/
def cloneInvSub : Submodule ℝ (DyckWordN n → ℝ) where
  carrier := {f | CloneInv n f}
  add_mem' := fun {f g} hf hg j x => by
    simp only [Pi.add_apply]; rw [hf j x, hg j x]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c f hf j x => by
    simp only [Pi.smul_apply, smul_eq_mul]; rw [hf j x]

lemma mem_cloneInvSub (f : DyckWordN n → ℝ) : f ∈ cloneInvSub n ↔ CloneInv n f := Iff.rfl

/-- `CloneInv` is membership in the sector `H_∅` of the sector decomposition. -/
theorem cloneInv_iff_inSector_empty (f : DyckWordN n → ℝ) :
    CloneInv n f ↔ SectorDec.InSector (∅ : Finset (Fin (n - 1))) f := by
  rw [SectorDec.inSector_iff]
  simp only [Finset.notMem_empty, if_false]
  constructor
  · intro hf j x
    exact hf _ x
  · intro hf j x
    by_cases h : 2 * (j : ℕ) + 2 < 2 * n
    · have hj : (j : ℕ) < n - 1 := by omega
      have he : cloneMap n j x = SectorDec.tau n ⟨j, hj⟩ x := rfl
      rw [he]
      exact hf _ x
    · have he : cloneMap n j x = x := Subtype.ext (by rw [cloneMap_val, cloneSwap_of_not j h])
      rw [he]

/-- `L_n` preserves `H_∅`. -/
theorem lap_cloneInv {f : DyckWordN n → ℝ} (hf : CloneInv n f) :
    CloneInv n (SectorDec.lap n f) := by
  rw [cloneInv_iff_inSector_empty] at hf ⊢
  exact SectorDec.lap_mem hf

variable {n}

/-- **The occupancy identification** `Φ : H_∅ ≃ ℝ^{E_{0,n−1}}`, `Φ f = descend f`, with inverse
`g ↦ g ∘ occState` (`liftM`). -/
noncomputable def quotientEquiv (hn : 1 ≤ n) :
    cloneInvSub n ≃ₗ[ℝ] (MotzkinState 0 (n - 1) → ℝ) where
  toFun f := descend n hn f.1
  invFun g := ⟨liftM n hn g, cloneInv_liftM n hn g⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := Subtype.ext (funext fun x => descend_occState n hn f.1 f.2 x)
  right_inv g := descend_liftM n hn g

lemma quotientEquiv_apply (hn : 1 ≤ n) (f : cloneInvSub n) :
    quotientEquiv hn f = descend n hn f.1 := rfl

lemma quotientEquiv_symm_apply (hn : 1 ≤ n) (g : MotzkinState 0 (n - 1) → ℝ) :
    ((quotientEquiv hn).symm g).1 = fun x => g (occState n hn x) := rfl

/-! ## Normalisations -/

variable (n) in
/-- `Z_{0,n−1} = ∑_c w(c)`. -/
noncomputable def Zw : ℝ := ∑ C : MotzkinState 0 (n - 1), (mWeight C.val : ℝ)

variable (n) in
/-- The inner product of `L²(E_{0,n−1}, μ_{0,n−1})`, `μ = w/Z`. -/
noncomputable def muInner (g h : MotzkinState 0 (n - 1) → ℝ) : ℝ :=
  ∑ C, (mWeight C.val : ℝ) / Zw n * g C * h C

variable (n) in
/-- The paper's native exchange form `𝒩_{0,n−1}` (against `μ = w/Z`). -/
noncomputable def nativeN (g : MotzkinState 0 (n - 1) → ℝ) : ℝ := nativeForm 0 (n - 1) g / Zw n

variable (n) in
/-- The bilinear form of `𝒩_{0,n−1}` (polarisation). -/
noncomputable def nativeB (g h : MotzkinState 0 (n - 1) → ℝ) : ℝ :=
  (nativeN n (g + h) - nativeN n (g - h)) / 4

/-- `Z_{0,n−1} = C_n = |D_n|` (each Motzkin state `c` has exactly `w(c)` lifts). -/
theorem Zw_eq (hn : 1 ≤ n) : Zw n = (Fintype.card (DyckWordN n) : ℝ) := by
  have h := sum_descend n hn (fun _ => (1 : ℝ)) (fun _ _ => rfl)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  rw [Zw, h]
  simp only [descend, mul_one]

/-- Unnormalised unitarity: `∑_x f x g x = ∑_c w(c) (Φf)(c) (Φg)(c)` on `H_∅`. -/
lemma sum_mul_descend (hn : 1 ≤ n) {f g : DyckWordN n → ℝ} (hf : CloneInv n f)
    (hg : CloneInv n g) :
    ∑ x, f x * g x = ∑ C, (mWeight C.val : ℝ) * descend n hn f C * descend n hn g C := by
  have h := sum_descend n hn (fun x => f x * g x) (fun j x => by simp only [hf j x, hg j x])
  rw [h]
  refine Finset.sum_congr rfl fun C _ => ?_
  simp only [descend]
  ring

/-- Polarisation of `⟨f, L_n g⟩` (unnormalised) through `dirich`. -/
lemma sum_mul_lap_polar (f g : DyckWordN n → ℝ) :
    ∑ x, f x * SectorDec.lap n g x = (dirich n (f + g) - dirich n (f - g)) / 4 := by
  rw [Laplacian.sum_mul_lap]
  unfold dirich
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  split_ifs <;> ring

/-! ## The bundled statement -/

/-- **Paper eq. `(eq:quotient)`, bundled.** For `n ≥ 1`, recording the interior clone-block
occupancies is a linear bijection `Φ = quotientEquiv hn : H_∅ ≃ ℝ^{E_{0,n−1}}`
(inverse `g ↦ g ∘ occState`) such that
1. `Φ f (occState x) = f x` (Φ records the occupancies; its inverse is the pullback);
2. `Z_{0,n−1} = C_n`;
3. `Φ` is unitary from `L²(π)|_{H_∅}` onto `L²(E_{0,n−1}, μ_{0,n−1})`:
   `⟨f, g⟩_π = ⟨Φf, Φg⟩_μ`;
4. `⟨f, L_n f⟩_π = 𝒩_{0,n−1}(Φf)` and, polarised, `⟨f, L_n g⟩_π = 𝒩_{0,n−1}(Φf, Φg)`, i.e.
   `L_n|_{H_∅} ≅ 𝒩_{0,n−1}` (and `L_n` maps `H_∅` into itself);
5. unnormalised: `∑ f² = ∑ w (Φf)²`, `∑ f = ∑ w Φf`, `dirich n f = nativeForm 0 (n−1) (Φf)`. -/
theorem eq_quotient (hn : 1 ≤ n) :
    (∀ f : cloneInvSub n, ∀ x, quotientEquiv hn f (occState n hn x) = f.1 x) ∧
    (∀ g : MotzkinState 0 (n - 1) → ℝ,
      ((quotientEquiv hn).symm g).1 = fun x => g (occState n hn x)) ∧
    Zw n = (Fintype.card (DyckWordN n) : ℝ) ∧
    (∀ f g : cloneInvSub n,
      Laplacian.piInner n f.1 g.1 = muInner n (quotientEquiv hn f) (quotientEquiv hn g)) ∧
    (∀ f : cloneInvSub n,
      Laplacian.piInner n f.1 (SectorDec.lap n f.1) = nativeN n (quotientEquiv hn f)) ∧
    (∀ f g : cloneInvSub n,
      Laplacian.piInner n f.1 (SectorDec.lap n g.1)
        = nativeB n (quotientEquiv hn f) (quotientEquiv hn g)) ∧
    (∀ f : cloneInvSub n, SectorDec.lap n f.1 ∈ cloneInvSub n) ∧
    (∀ f : cloneInvSub n,
      nrm2 n f.1 = ∑ C, (mWeight C.val : ℝ) * quotientEquiv hn f C ^ 2 ∧
      ∑ x, f.1 x = ∑ C, (mWeight C.val : ℝ) * quotientEquiv hn f C ∧
      dirich n f.1 = nativeForm 0 (n - 1) (quotientEquiv hn f)) := by
  have hZ := Zw_eq hn
  have hdir : ∀ f : cloneInvSub n, dirich n f.1 = nativeForm 0 (n - 1) (quotientEquiv hn f) :=
    fun f => dirich_descend n hn f.1 f.2
  refine ⟨fun f x => descend_occState n hn f.1 f.2 x, fun g => rfl, hZ, ?_, ?_, ?_,
    fun f => lap_cloneInv n f.2, fun f => ⟨nrm2_descend n hn f.1 f.2, sum_descend n hn f.1 f.2,
      hdir f⟩⟩
  · intro f g
    rw [Laplacian.piInner, sum_mul_descend hn f.2 g.2, muInner, hZ, Finset.sum_div]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [quotientEquiv_apply, quotientEquiv_apply]
    ring
  · intro f
    rw [Laplacian.piInner, ← Laplacian.dirich_eq_sum_mul_lap, hdir f, nativeN, hZ]
  · intro f g
    have hadd : dirich n (f.1 + g.1)
        = nativeForm 0 (n - 1) (quotientEquiv hn f + quotientEquiv hn g) := by
      rw [← map_add]; exact hdir (f + g)
    have hsub : dirich n (f.1 - g.1)
        = nativeForm 0 (n - 1) (quotientEquiv hn f - quotientEquiv hn g) := by
      rw [← map_sub]; exact hdir (f - g)
    rw [Laplacian.piInner, sum_mul_lap_polar, hadd, hsub, nativeB, nativeN, nativeN, hZ]
    ring

end QuotientBundle
end DyckCert
