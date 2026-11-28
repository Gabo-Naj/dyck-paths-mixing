/-
The full clone-sector decomposition (paper eq. `eq:sectors`):

  `L²(D_n, π) = ⊕_{J ⊆ [n−1]} H_J`,

where `f ∈ H_J` iff `f` is odd under `τ_j` for `j ∈ J` and even under `τ_j` for `j ∉ J`; the
sum is orthogonal for the uniform measure and `L_n` preserves every `H_J`.

**Indexing.** The paper's blocks are `B_j = {2j, 2j+1}` (1-indexed positions), `1 ≤ j ≤ n−1`.
`cloneSwap n j` (`j : Fin n`) swaps the 0-indexed positions `2j+1, 2j+2`, i.e. the 1-indexed
positions `2(j+1), 2(j+1)+1`: Lean's block `j` is the paper's `B_{j+1}`, and `j = n−1` is the
degenerate (identity) case.  We therefore index the interior blocks by `j : Fin (n−1)`, with
`τ_j := cloneMap n (Fin.castLE _ j)` (paper's `τ_{j+1}`), and the sectors by
`J : Finset (Fin (n−1))` (paper's `J ⊆ [n−1]`, shifted by one).

The sector projection is `P_J = ∏_{j ∈ J} (I − τ_j)/2 · ∏_{j ∉ J} (I + τ_j)/2`, realised as the
composite of the `n−1` one-block factors in the order of `List.finRange (n−1)` (the factors
commute, `fac_comm`).
-/
import Dyckcert.SpectralGap.GapUpperExact
namespace DyckCert
namespace SectorDec

open Finset

variable {n : ℕ}

/-! ## Interior blocks and their involutions -/

/-- Lean's interior block `j : Fin (n−1)` as an index of `cloneSwap`. -/
def blk (n : ℕ) (j : Fin (n - 1)) : Fin n := Fin.castLE (Nat.sub_le n 1) j

@[simp] lemma blk_val (j : Fin (n - 1)) : ((blk n j : Fin n) : ℕ) = j := rfl

/-- The clone involution `τ_j` of the interior block `j` (paper's `τ_{j+1}`). -/
def tau (n : ℕ) (j : Fin (n - 1)) : DyckWordN n → DyckWordN n := cloneMap n (blk n j)

/-- **Indexing convention**: `τ_j` swaps the 0-indexed letters `2j+1, 2j+2`, i.e. the paper's
block `B_{j+1} = {2(j+1), 2(j+1)+1}` (1-indexed); it is never degenerate. -/
lemma tau_val (j : Fin (n - 1)) (x : DyckWordN n) :
    (tau n j x).1 = x.1 ∘ Equiv.swap (⟨2 * (j : ℕ) + 1, by omega⟩ : Fin (2 * n))
      ⟨2 * (j : ℕ) + 2, by omega⟩ := by
  have h : 2 * ((blk n j : Fin n) : ℕ) + 2 < 2 * n := by simp only [blk_val]; omega
  change cloneSwap n (blk n j) x.1 = _
  unfold cloneSwap
  rw [dif_pos h]
  rfl

lemma tau_tau (j : Fin (n - 1)) (x : DyckWordN n) : tau n j (tau n j x) = x :=
  cloneMap_involutive n _ x

/-- The clone transpositions of positions commute. -/
lemma clonePos_comm (a b : Fin n) (m : Fin (2 * n)) :
    clonePos n a (clonePos n b m) = clonePos n b (clonePos n a m) := by
  unfold clonePos
  split_ifs with ha hb hb
  · apply Fin.ext
    simp only [Equiv.swap_apply_def]
    split_ifs <;> simp only [Fin.ext_iff] at * <;> omega
  · rfl
  · rfl
  · rfl

/-- **The clone involutions commute.** -/
lemma cloneMap_comm (a b : Fin n) (x : DyckWordN n) :
    cloneMap n a (cloneMap n b x) = cloneMap n b (cloneMap n a x) := by
  apply Subtype.ext
  simp only [cloneMap_val, cloneSwap_eq_comp]
  funext m
  simp only [Function.comp_apply, clonePos_comm]

lemma tau_comm (i j : Fin (n - 1)) (x : DyckWordN n) :
    tau n i (tau n j x) = tau n j (tau n i x) := cloneMap_comm _ _ x

/-! ## Sectors and the one-block factors -/

/-- The sign `−1` (if `j ∈ J`) or `+1` (if `j ∉ J`) prescribed by `J` at block `j`. -/
def sgn (J : Finset (Fin (n - 1))) (j : Fin (n - 1)) : ℝ := if j ∈ J then -1 else 1

lemma sgn_mul_self (J : Finset (Fin (n - 1))) (j : Fin (n - 1)) : sgn J j * sgn J j = 1 := by
  unfold sgn; split_ifs <;> norm_num

lemma sgn_insert_of_ne {i j : Fin (n - 1)} (J : Finset (Fin (n - 1))) (h : j ≠ i) :
    sgn (insert i J) j = sgn J j := by
  unfold sgn; simp [Finset.mem_insert, h]

/-- `f` has the parity prescribed by `J` at block `j`. -/
def ParAt (J : Finset (Fin (n - 1))) (j : Fin (n - 1)) (f : DyckWordN n → ℝ) : Prop :=
  ∀ x, f (tau n j x) = sgn J j * f x

/-- **The sector `H_J`**: odd under `τ_j` for `j ∈ J`, even under `τ_j` for `j ∉ J`. -/
def InSector (J : Finset (Fin (n - 1))) (f : DyckWordN n → ℝ) : Prop := ∀ j, ParAt J j f

lemma inSector_iff (J : Finset (Fin (n - 1))) (f : DyckWordN n → ℝ) :
    InSector J f ↔ ∀ j x, f (tau n j x) = if j ∈ J then - f x else f x := by
  unfold InSector ParAt sgn
  refine forall_congr' fun j => forall_congr' fun x => ?_
  split_ifs <;> simp

/-- The one-block factor of `P_J`: `(I − τ_j)/2` if `j ∈ J`, `(I + τ_j)/2` if `j ∉ J`. -/
noncomputable def fac (J : Finset (Fin (n - 1))) (j : Fin (n - 1)) (f : DyckWordN n → ℝ) :
    DyckWordN n → ℝ :=
  fun x => (f x + sgn J j * f (tau n j x)) / 2

lemma fac_eq (J : Finset (Fin (n - 1))) (j : Fin (n - 1)) (f : DyckWordN n → ℝ) :
    fac J j f = if j ∈ J then fMinus n (blk n j) f else fPlus n (blk n j) f := by
  funext x
  unfold fac sgn fMinus fPlus tau
  split_ifs <;> ring

lemma fac_par (J : Finset (Fin (n - 1))) (j : Fin (n - 1)) (f : DyckWordN n → ℝ) :
    ParAt J j (fac J j f) := by
  intro x
  have h := sgn_mul_self J j
  simp only [fac, tau_tau]
  linear_combination (- f (tau n j x) / 2) * h

lemma fac_pres {K : Finset (Fin (n - 1))} {j : Fin (n - 1)} {f : DyckWordN n → ℝ}
    (hf : ParAt K j f) (J : Finset (Fin (n - 1))) (i : Fin (n - 1)) : ParAt K j (fac J i f) := by
  intro x
  simp only [fac]
  rw [hf x, tau_comm i j, hf (tau n i x)]
  ring

lemma fac_of_par {J : Finset (Fin (n - 1))} {j : Fin (n - 1)} {f : DyckWordN n → ℝ}
    (hf : ParAt J j f) : fac J j f = f := by
  funext x
  have h := sgn_mul_self J j
  simp only [fac, hf x]
  linear_combination (f x / 2) * h

lemma fac_of_par_opp {J K : Finset (Fin (n - 1))} {j : Fin (n - 1)} {f : DyckWordN n → ℝ}
    (hf : ParAt K j f) (hJK : sgn J j = -sgn K j) : fac J j f = 0 := by
  funext x
  have h := sgn_mul_self K j
  simp only [fac, hf x, hJK, Pi.zero_apply]
  linear_combination (- f x / 2) * h

lemma fac_zero (J : Finset (Fin (n - 1))) (j : Fin (n - 1)) :
    fac J j (0 : DyckWordN n → ℝ) = 0 := by
  funext x; simp [fac]

lemma fac_add (J : Finset (Fin (n - 1))) (j : Fin (n - 1)) (f g : DyckWordN n → ℝ) :
    fac J j (f + g) = fac J j f + fac J j g := by
  funext x; simp only [fac, Pi.add_apply]; ring

lemma fac_smul (J : Finset (Fin (n - 1))) (j : Fin (n - 1)) (c : ℝ) (f : DyckWordN n → ℝ) :
    fac J j (c • f) = c • fac J j f := by
  funext x; simp only [fac, Pi.smul_apply, smul_eq_mul]; ring

/-- The one-block factors commute. -/
lemma fac_comm (J K : Finset (Fin (n - 1))) (i j : Fin (n - 1)) (f : DyckWordN n → ℝ) :
    fac J i (fac K j f) = fac K j (fac J i f) := by
  funext x
  simp only [fac]
  rw [tau_comm j i x]
  ring

/-- `(I + τ_j)/2 + (I − τ_j)/2 = I`. -/
lemma fac_add_fac_opp (J K : Finset (Fin (n - 1))) (j : Fin (n - 1)) (hJK : sgn J j = -sgn K j)
    (f : DyckWordN n → ℝ) : fac J j f + fac K j f = f := by
  funext x
  simp only [fac, Pi.add_apply, hJK]
  ring

/-! ## Composites of the factors -/

/-- Composite of the one-block factors over a list of blocks (last block applied first). -/
noncomputable def projL (J : Finset (Fin (n - 1))) :
    List (Fin (n - 1)) → (DyckWordN n → ℝ) → DyckWordN n → ℝ
  | [], f => f
  | j :: l, f => fac J j (projL J l f)

@[simp] lemma projL_nil (J : Finset (Fin (n - 1))) (f : DyckWordN n → ℝ) :
    projL J [] f = f := rfl

@[simp] lemma projL_cons (J : Finset (Fin (n - 1))) (j : Fin (n - 1)) (l : List (Fin (n - 1)))
    (f : DyckWordN n → ℝ) : projL J (j :: l) f = fac J j (projL J l f) := rfl

lemma projL_par_mem (J : Finset (Fin (n - 1))) (f : DyckWordN n → ℝ) :
    ∀ l : List (Fin (n - 1)), ∀ j ∈ l, ParAt J j (projL J l f)
  | [], j, hj => absurd hj List.not_mem_nil
  | i :: l, j, hj => by
    rcases List.mem_cons.mp hj with rfl | hj
    · exact fac_par J _ _
    · exact fac_pres (projL_par_mem J f l j hj) J i

lemma projL_pres {K : Finset (Fin (n - 1))} {j : Fin (n - 1)} {f : DyckWordN n → ℝ}
    (hf : ParAt K j f) (J : Finset (Fin (n - 1))) :
    ∀ l : List (Fin (n - 1)), ParAt K j (projL J l f)
  | [] => hf
  | i :: l => fac_pres (projL_pres hf J l) J i

lemma projL_of_mem {J : Finset (Fin (n - 1))} {f : DyckWordN n → ℝ} (hf : InSector J f) :
    ∀ l : List (Fin (n - 1)), projL J l f = f
  | [] => rfl
  | i :: l => by rw [projL_cons, projL_of_mem hf l, fac_of_par (hf i)]

lemma projL_zero (J : Finset (Fin (n - 1))) :
    ∀ l : List (Fin (n - 1)), projL J l (0 : DyckWordN n → ℝ) = 0
  | [] => rfl
  | i :: l => by rw [projL_cons, projL_zero J l, fac_zero]

lemma projL_of_mem_opp {J K : Finset (Fin (n - 1))} {f : DyckWordN n → ℝ} (hf : InSector K f)
    {j : Fin (n - 1)} (hJK : sgn J j = -sgn K j) :
    ∀ l : List (Fin (n - 1)), j ∈ l → projL J l f = 0
  | [], hj => absurd hj List.not_mem_nil
  | i :: l, hj => by
    rw [projL_cons]
    by_cases hij : j ∈ l
    · rw [projL_of_mem_opp hf hJK l hij, fac_zero]
    · have e : j = i := by
        rcases List.mem_cons.mp hj with h | h
        · exact h
        · exact absurd h hij
      subst e
      exact fac_of_par_opp (projL_pres (hf j) J l) hJK

lemma projL_insert {i : Fin (n - 1)} (J : Finset (Fin (n - 1))) (f : DyckWordN n → ℝ) :
    ∀ l : List (Fin (n - 1)), i ∉ l → projL (insert i J) l f = projL J l f
  | [], _ => rfl
  | j :: l, h => by
    have hji : j ≠ i := fun e => h (e ▸ List.mem_cons_self ..)
    have hl : i ∉ l := fun e => h (List.mem_cons_of_mem _ e)
    simp only [projL_cons, projL_insert J f l hl]
    funext x
    simp only [fac, sgn_insert_of_ne J hji]

lemma projL_add (J : Finset (Fin (n - 1))) (f g : DyckWordN n → ℝ) :
    ∀ l : List (Fin (n - 1)), projL J l (f + g) = projL J l f + projL J l g
  | [] => rfl
  | i :: l => by rw [projL_cons, projL_add J f g l, fac_add]; rfl

lemma projL_smul (J : Finset (Fin (n - 1))) (c : ℝ) (f : DyckWordN n → ℝ) :
    ∀ l : List (Fin (n - 1)), projL J l (c • f) = c • projL J l f
  | [] => rfl
  | i :: l => by rw [projL_cons, projL_smul J c f l, fac_smul]; rfl

/-- Expanding `∏_j ((I+τ_j)/2 + (I−τ_j)/2) = I` over the blocks of a duplicate-free list. -/
lemma projL_sum (f : DyckWordN n → ℝ) :
    ∀ l : List (Fin (n - 1)), l.Nodup → ∑ J ∈ l.toFinset.powerset, projL J l f = f
  | [], _ => by simp
  | i :: l, hnd => by
    have hi : i ∉ l := (List.nodup_cons.mp hnd).1
    have hl := (List.nodup_cons.mp hnd).2
    have hi' : i ∉ l.toFinset := by simpa using hi
    rw [List.toFinset_cons, Finset.sum_powerset_insert hi', ← Finset.sum_add_distrib]
    conv_rhs => rw [← projL_sum f l hl]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hit : i ∉ t := fun h => hi' (Finset.mem_powerset.mp ht h)
    rw [projL_cons, projL_cons, projL_insert t f l hi]
    exact fac_add_fac_opp t (insert i t) i (by simp [sgn, hit]) _

/-! ## The sector projections `P_J` -/

/-- **The sector projection** `P_J = ∏_{j∈J} (I − τ_j)/2 · ∏_{j∉J} (I + τ_j)/2`. -/
noncomputable def secProj (J : Finset (Fin (n - 1))) (f : DyckWordN n → ℝ) : DyckWordN n → ℝ :=
  projL J (List.finRange (n - 1)) f

lemma exists_sgn_opp {J K : Finset (Fin (n - 1))} (h : J ≠ K) :
    ∃ j, sgn J j = -sgn K j := by
  by_contra hc
  apply h
  ext j
  constructor
  · intro hJ; by_contra hK; exact hc ⟨j, by simp [sgn, hJ, hK]⟩
  · intro hK; by_contra hJ; exact hc ⟨j, by simp [sgn, hJ, hK]⟩

/-- The range of `P_J` lies in `H_J`. -/
theorem secProj_mem (J : Finset (Fin (n - 1))) (f : DyckWordN n → ℝ) :
    InSector J (secProj J f) :=
  fun j => projL_par_mem J f _ j (List.mem_finRange j)

/-- `P_J` is the identity on `H_J`. -/
theorem secProj_of_mem {J : Finset (Fin (n - 1))} {f : DyckWordN n → ℝ} (hf : InSector J f) :
    secProj J f = f :=
  projL_of_mem hf _

/-- `P_J` kills `H_K` for `K ≠ J`. -/
theorem secProj_of_mem_ne {J K : Finset (Fin (n - 1))} {f : DyckWordN n → ℝ}
    (hf : InSector K f) (hJK : J ≠ K) : secProj J f = 0 := by
  obtain ⟨j, hj⟩ := exists_sgn_opp hJK
  exact projL_of_mem_opp hf hj _ (List.mem_finRange j)

/-- **Idempotence**: `P_J P_J = P_J`. -/
theorem secProj_idem (J : Finset (Fin (n - 1))) (f : DyckWordN n → ℝ) :
    secProj J (secProj J f) = secProj J f :=
  secProj_of_mem (secProj_mem J f)

/-- **Orthogonality of the idempotents**: `P_J P_K = 0` for `J ≠ K`. -/
theorem secProj_orth {J K : Finset (Fin (n - 1))} (hJK : J ≠ K) (f : DyckWordN n → ℝ) :
    secProj J (secProj K f) = 0 :=
  secProj_of_mem_ne (secProj_mem K f) hJK

/-- **Resolution of the identity**: `∑_{J ⊆ [n−1]} P_J = I`. -/
theorem secProj_sum (f : DyckWordN n → ℝ) :
    ∑ J : Finset (Fin (n - 1)), secProj J f = f := by
  have h := projL_sum f (List.finRange (n - 1)) (List.nodup_finRange _)
  rw [List.toFinset_finRange, Finset.powerset_univ] at h
  exact h

/-- **The range of `P_J` is exactly `H_J`.** -/
theorem range_secProj (J : Finset (Fin (n - 1))) :
    Set.range (secProj (n := n) J) = {f | InSector J f} := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩; exact secProj_mem J g
  · intro hf; exact ⟨f, secProj_of_mem hf⟩

/-- `P_J` as a linear operator on `ℝ^{D_n}`. -/
noncomputable def secProjLin (n : ℕ) (J : Finset (Fin (n - 1))) :
    (DyckWordN n → ℝ) →ₗ[ℝ] (DyckWordN n → ℝ) where
  toFun := secProj J
  map_add' f g := projL_add J f g _
  map_smul' c f := projL_smul J c f _

@[simp] lemma secProjLin_apply (J : Finset (Fin (n - 1))) (f : DyckWordN n → ℝ) :
    secProjLin n J f = secProj J f := rfl

/-- **Orthogonal idempotents summing to the identity** (operator form). -/
theorem secProjLin_algebra :
    (∀ J : Finset (Fin (n - 1)), secProjLin n J * secProjLin n J = secProjLin n J) ∧
    (∀ J K : Finset (Fin (n - 1)), J ≠ K → secProjLin n J * secProjLin n K = 0) ∧
    ∑ J : Finset (Fin (n - 1)), secProjLin n J = 1 := by
  refine ⟨fun J => LinearMap.ext fun f => ?_, fun J K hJK => LinearMap.ext fun f => ?_,
    LinearMap.ext fun f => ?_⟩
  · exact secProj_idem J f
  · exact secProj_orth hJK f
  · rw [LinearMap.coe_sum, Finset.sum_apply]
    exact secProj_sum f

/-! ## Orthogonality for the uniform measure -/

/-- **`H_J ⊥ H_K` for `J ≠ K`** (uniform measure; unnormalised sums). -/
theorem sector_orth {J K : Finset (Fin (n - 1))} (hJK : J ≠ K) {f g : DyckWordN n → ℝ}
    (hf : InSector J f) (hg : InSector K g) : ∑ x, f x * g x = 0 := by
  obtain ⟨j, hj⟩ := exists_sgn_opp hJK
  have h1 : ∑ x, f (tau n j x) * g (tau n j x) = ∑ x, f x * g x :=
    sum_cloneMap (blk n j) (fun x => f x * g x)
  have h2 : ∑ x, f (tau n j x) * g (tau n j x) = - ∑ x, f x * g x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hf j x, hg j x, hj]
    linear_combination (-(f x * g x)) * sgn_mul_self K j
  linarith

lemma inner_secProj_left (J : Finset (Fin (n - 1))) (f g : DyckWordN n → ℝ) :
    ∑ x, secProj J f x * g x = ∑ x, secProj J f x * secProj J g x := by
  have hg : ∀ x, g x = ∑ K : Finset (Fin (n - 1)), secProj K g x := fun x => by
    conv_lhs => rw [← secProj_sum g]
    rw [Finset.sum_apply]
  calc ∑ x, secProj J f x * g x
      = ∑ x, ∑ K : Finset (Fin (n - 1)), secProj J f x * secProj K g x :=
        Finset.sum_congr rfl fun x _ => by rw [hg x, Finset.mul_sum]
    _ = ∑ K : Finset (Fin (n - 1)), ∑ x, secProj J f x * secProj K g x := Finset.sum_comm
    _ = ∑ x, secProj J f x * secProj J g x :=
        Finset.sum_eq_single J
          (fun K _ hK => sector_orth (Ne.symm hK) (secProj_mem J f) (secProj_mem K g))
          (by simp)

/-- **`P_J` is self-adjoint** for the uniform measure, hence an orthogonal projection. -/
theorem secProj_selfAdj (J : Finset (Fin (n - 1))) (f g : DyckWordN n → ℝ) :
    ∑ x, secProj J f x * g x = ∑ x, f x * secProj J g x := by
  rw [inner_secProj_left]
  have h := inner_secProj_left J g f
  rw [Finset.sum_congr rfl fun x _ => mul_comm (f x) (secProj J g x), h]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- **Pythagoras over the sectors**: `‖f‖² = ∑_J ‖P_J f‖²`. -/
theorem nrm2_secProj (f : DyckWordN n → ℝ) :
    nrm2 n f = ∑ J : Finset (Fin (n - 1)), nrm2 n (secProj J f) := by
  have hf : ∀ x, f x = ∑ K : Finset (Fin (n - 1)), secProj K f x := fun x => by
    conv_lhs => rw [← secProj_sum f]
    rw [Finset.sum_apply]
  calc nrm2 n f = ∑ x, f x * ∑ K : Finset (Fin (n - 1)), secProj K f x :=
        Finset.sum_congr rfl fun x _ => by rw [sq, ← hf x]
    _ = ∑ K : Finset (Fin (n - 1)), ∑ x, f x * secProj K f x := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ J : Finset (Fin (n - 1)), nrm2 n (secProj J f) := by
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [← secProj_selfAdj, inner_secProj_left]
        exact Finset.sum_congr rfl fun x _ => (sq _).symm

/-! ## `H_J` as a submodule, and the internal direct sum -/

/-- The sector `H_J` as a subspace of `L²(D_n, π) = ℝ^{D_n}`. -/
def sectorSub (n : ℕ) (J : Finset (Fin (n - 1))) : Submodule ℝ (DyckWordN n → ℝ) where
  carrier := {f | InSector J f}
  add_mem' := by
    intro f g hf hg j x
    simp only [Pi.add_apply, hf j x, hg j x]; ring
  zero_mem' := by intro j x; simp
  smul_mem' := by
    intro c f hf j x
    simp only [Pi.smul_apply, smul_eq_mul, hf j x]; ring

@[simp] lemma mem_sectorSub (J : Finset (Fin (n - 1))) (f : DyckWordN n → ℝ) :
    f ∈ sectorSub n J ↔ InSector J f := Iff.rfl

lemma coe_directSum (x : DirectSum (Finset (Fin (n - 1))) fun J => sectorSub n J) :
    DirectSum.coeAddMonoidHom (fun J => sectorSub n J) x
      = ∑ J : Finset (Fin (n - 1)), ((x J : sectorSub n J) : DyckWordN n → ℝ) := by
  conv_lhs => rw [← DirectSum.sum_univ_of x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun J _ => DirectSum.coeAddMonoidHom_of _ _ _

lemma secProj_sum_sectors (g : Finset (Fin (n - 1)) → DyckWordN n → ℝ)
    (hg : ∀ J, InSector J (g J)) (K : Finset (Fin (n - 1))) :
    secProj K (∑ J : Finset (Fin (n - 1)), g J) = g K := by
  have h := map_sum (secProjLin n K) g Finset.univ
  simp only [secProjLin_apply] at h
  rw [h, Finset.sum_eq_single K (fun J _ hJ => secProj_of_mem_ne (hg J) (Ne.symm hJ))
    (by simp), secProj_of_mem (hg K)]

/-- **Paper eq. `eq:sectors`**: `L²(D_n, π) = ⊕_{J ⊆ [n−1]} H_J` (internal direct sum). -/
theorem sectors_isInternal :
    DirectSum.IsInternal (fun J : Finset (Fin (n - 1)) => sectorSub n J) := by
  constructor
  · intro a b hab
    rw [coe_directSum, coe_directSum] at hab
    ext K : 1
    apply Subtype.ext
    have ha := secProj_sum_sectors (fun J => ((a J : sectorSub n J) : DyckWordN n → ℝ))
      (fun J => (a J).2) K
    have hb := secProj_sum_sectors (fun J => ((b J : sectorSub n J) : DyckWordN n → ℝ))
      (fun J => (b J).2) K
    rw [← ha, ← hb, hab]
  · intro f
    refine ⟨∑ J : Finset (Fin (n - 1)),
      DirectSum.of (fun J => sectorSub n J) J ⟨secProj J f, secProj_mem J f⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    exact secProj_sum f

/-! ## `L_n` commutes with every `P_J` and preserves every `H_J` -/

/-- The generator `(L_n f)(x) = ∑_{y ∼ x} (f(x) − f(y))` (paper's `L_n`). -/
noncomputable def lap (n : ℕ) (f : DyckWordN n → ℝ) (x : DyckWordN n) : ℝ :=
  ∑ y, if Adj n x y then f x - f y else 0

lemma lap_lin (f g : DyckWordN n → ℝ) (a b : ℝ) (x : DyckWordN n) :
    lap n (fun y => a * f y + b * g y) x = a * lap n f x + b * lap n g x := by
  simp only [lap, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

/-- `τ_j` commutes with `L_n` (graph automorphism, `adj_cloneMap`). -/
lemma lap_tau (j : Fin (n - 1)) (f : DyckWordN n → ℝ) (x : DyckWordN n) :
    lap n (fun y => f (tau n j y)) x = lap n f (tau n j x) := by
  unfold lap
  rw [← sum_cloneMap (blk n j)
    (fun y => if Adj n (tau n j x) y then f (tau n j x) - f y else 0)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h : Adj n x y ↔ Adj n (tau n j x) (tau n j y) := adj_cloneMap (blk n j) x y
  change (if Adj n x y then f (tau n j x) - f (tau n j y) else 0)
    = (if Adj n (tau n j x) (tau n j y) then f (tau n j x) - f (tau n j y) else 0)
  by_cases hxy : Adj n x y
  · rw [if_pos hxy, if_pos (h.mp hxy)]
  · rw [if_neg hxy, if_neg (fun h' => hxy (h.mpr h'))]

lemma lap_fac (J : Finset (Fin (n - 1))) (j : Fin (n - 1)) (f : DyckWordN n → ℝ) :
    lap n (fac J j f) = fac J j (lap n f) := by
  funext x
  have e : fac J j f = fun y => (1 / 2) * f y + (sgn J j / 2) * f (tau n j y) := by
    funext y; simp only [fac]; ring
  rw [e, lap_lin, lap_tau]
  simp only [fac]
  ring

lemma lap_projL (J : Finset (Fin (n - 1))) (f : DyckWordN n → ℝ) :
    ∀ l : List (Fin (n - 1)), lap n (projL J l f) = projL J l (lap n f)
  | [] => rfl
  | i :: l => by rw [projL_cons, projL_cons, lap_fac, lap_projL J f l]

/-- **`P_J` commutes with `L_n`.** -/
theorem lap_secProj (J : Finset (Fin (n - 1))) (f : DyckWordN n → ℝ) :
    lap n (secProj J f) = secProj J (lap n f) :=
  lap_projL J f _

/-- **`L_n` preserves each sector `H_J`.** -/
theorem lap_mem {J : Finset (Fin (n - 1))} {f : DyckWordN n → ℝ} (hf : InSector J f) :
    InSector J (lap n f) := by
  rw [← secProj_of_mem hf, lap_secProj]
  exact secProj_mem J _

/-- `L_n` as a linear operator. -/
noncomputable def lapLin (n : ℕ) : (DyckWordN n → ℝ) →ₗ[ℝ] (DyckWordN n → ℝ) where
  toFun := lap n
  map_add' f g := by
    funext x
    have h := lap_lin f g 1 1 x
    simp only [one_mul] at h
    exact h
  map_smul' c f := by
    funext x
    have h := lap_lin f f c 0 x
    simp only [zero_mul, add_zero] at h
    exact h

/-- Operator form: `P_J L_n = L_n P_J`, and `L_n (H_J) ⊆ H_J`. -/
theorem secProjLin_comm_lap (J : Finset (Fin (n - 1))) :
    secProjLin n J * lapLin n = lapLin n * secProjLin n J ∧
    (sectorSub n J).map (lapLin n) ≤ sectorSub n J := by
  refine ⟨LinearMap.ext fun f => (lap_secProj J f).symm, ?_⟩
  rintro g ⟨f, hf, rfl⟩
  exact lap_mem hf

/-- The Dirichlet form splits over the sectors: `E(f) = ∑_J E(P_J f)`. -/
theorem dirich_secProj (f : DyckWordN n → ℝ) :
    dirich n f = ∑ J : Finset (Fin (n - 1)), dirich n (secProj J f) := by
  have hL : ∀ x, lap n f x = ∑ K : Finset (Fin (n - 1)), secProj K (lap n f) x := fun x => by
    conv_lhs => rw [← secProj_sum (lap n f)]
    rw [Finset.sum_apply]
  rw [dirich_eq_inner_lap]
  calc ∑ x, f x * ∑ y, (if Adj n x y then f x - f y else 0)
      = ∑ x, f x * ∑ K : Finset (Fin (n - 1)), secProj K (lap n f) x :=
        Finset.sum_congr rfl fun x _ => by rw [← hL x]; rfl
    _ = ∑ K : Finset (Fin (n - 1)), ∑ x, f x * secProj K (lap n f) x := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ J : Finset (Fin (n - 1)), dirich n (secProj J f) := by
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [dirich_eq_inner_lap, ← secProj_selfAdj, inner_secProj_left, ← lap_secProj]
        rfl

/-! ## Summary: paper eq. `eq:sectors` -/

/-- `range P_J = H_J` (submodule form). -/
theorem range_secProjLin (J : Finset (Fin (n - 1))) :
    LinearMap.range (secProjLin n J) = sectorSub n J := by
  ext f
  rw [LinearMap.mem_range, mem_sectorSub]
  constructor
  · rintro ⟨g, rfl⟩; exact secProj_mem J g
  · intro hf; exact ⟨f, secProj_of_mem hf⟩

/-- **Paper eq. `eq:sectors`, complete.**  With `τ_j` (`j : Fin (n−1)`, paper's `τ_{j+1}`) and
`H_J = {f : f ∘ τ_j = −f (j ∈ J), f ∘ τ_j = f (j ∉ J)}`:
* `ℝ^{D_n} = ⊕_{J ⊆ [n−1]} H_J` (internal direct sum);
* `H_J ⊥ H_K` for `J ≠ K` (uniform measure);
* `P_J = ∏_{j∈J}(I−τ_j)/2 ∏_{j∉J}(I+τ_j)/2` are self-adjoint orthogonal idempotents summing
  to `I`, with range exactly `H_J`;
* `L_n` commutes with every `P_J` and preserves every `H_J`. -/
theorem sectors_decomposition (n : ℕ) :
    DirectSum.IsInternal (fun J : Finset (Fin (n - 1)) => sectorSub n J) ∧
    (∀ J K : Finset (Fin (n - 1)), J ≠ K → ∀ f ∈ sectorSub n J, ∀ g ∈ sectorSub n K,
      ∑ x, f x * g x = 0) ∧
    (∀ J : Finset (Fin (n - 1)), LinearMap.range (secProjLin n J) = sectorSub n J) ∧
    (∀ J : Finset (Fin (n - 1)), secProjLin n J * secProjLin n J = secProjLin n J) ∧
    (∀ J K : Finset (Fin (n - 1)), J ≠ K → secProjLin n J * secProjLin n K = 0) ∧
    ∑ J : Finset (Fin (n - 1)), secProjLin n J = 1 ∧
    (∀ (J : Finset (Fin (n - 1))) (f g : DyckWordN n → ℝ),
      ∑ x, secProjLin n J f x * g x = ∑ x, f x * secProjLin n J g x) ∧
    (∀ J : Finset (Fin (n - 1)), secProjLin n J * lapLin n = lapLin n * secProjLin n J) ∧
    (∀ J : Finset (Fin (n - 1)), ∀ f ∈ sectorSub n J, lapLin n f ∈ sectorSub n J) := by
  obtain ⟨h1, h2, h3⟩ := secProjLin_algebra (n := n)
  exact ⟨sectors_isInternal, fun J K hJK f hf g hg => sector_orth hJK hf hg, range_secProjLin,
    h1, h2, h3, secProj_selfAdj, fun J => (secProjLin_comm_lap J).1, fun J f hf => lap_mem hf⟩

end SectorDec
end DyckCert
