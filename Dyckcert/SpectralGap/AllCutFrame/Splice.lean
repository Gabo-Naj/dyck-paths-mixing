/-
The Markov property of the height process under the uniform Dyck
measure (paper, proof of Lemma `lem:allcutframe`: "The heights form a Markov chain
as the cut advances").

Proof by splicing: for two Dyck words with the same height at cut `j`, exchanging
their suffixes after `j` gives two Dyck words.  The exchange is an involution of
`Φ × Φ` (`Φ` = the fibre of `H_j`), which yields conditional independence of the
past and the future given `H_j`.
-/
import Dyckcert.SpectralGap.AllCutFrame.Basic
namespace DyckCert
namespace ACF

open Finset

variable {n : ℕ}

/-- The first `j` letters of `x` followed by the letters of `y` from position `j` on. -/
def spliceW (j : ℕ) (x y : Fin (2 * n) → Bool) : Fin (2 * n) → Bool :=
  fun i => if (i : ℕ) < j then x i else y i

lemma height_splice_le (j k : ℕ) (hk : k ≤ j) (x y : Fin (2 * n) → Bool) :
    height n (spliceW j x y) k = height n x k := by
  rw [height_eq_sum, height_eq_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : (m : ℕ) < k
  · have : (m : ℕ) < j := lt_of_lt_of_le hm hk
    simp [hm, spliceW, this]
  · simp [hm]

lemma height_splice_ge (j k : ℕ) (hk : j ≤ k) (x y : Fin (2 * n) → Bool) :
    height n (spliceW j x y) k = height n x j + height n y k - height n y j := by
  rw [height_eq_sum, height_eq_sum, height_eq_sum, height_eq_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h1 : (m : ℕ) < j
  · have h2 : (m : ℕ) < k := lt_of_lt_of_le h1 hk
    simp [h1, h2, spliceW]
  · by_cases h2 : (m : ℕ) < k
    · simp [h1, h2, spliceW]
    · simp [h1, h2]

lemma isDyck_splice (j : ℕ) (hj : j ≤ 2 * n) {x y : Fin (2 * n) → Bool} (hx : IsDyck n x)
    (hy : IsDyck n y) (h : height n x j = height n y j) : IsDyck n (spliceW j x y) := by
  refine ⟨fun k hk => ?_, ?_⟩
  · rcases le_total k j with hkj | hjk
    · rw [height_splice_le j k hkj]; exact hx.1 k hk
    · rw [height_splice_ge j k hjk, h]; have := hy.1 k hk; linarith
  · rw [height_splice_ge j (2 * n) hj, h, hy.2]; ring

/-- Splicing on Dyck words (junk value `x` if the heights at `j` differ). -/
def spliceD (j : ℕ) (x y : DyckWordN n) : DyckWordN n :=
  if h : IsDyck n (spliceW j x.1 y.1) then ⟨_, h⟩ else x

lemma spliceD_val (j : ℕ) (hj : j ≤ 2 * n) {x y : DyckWordN n}
    (h : height n x.1 j = height n y.1 j) : (spliceD j x y).1 = spliceW j x.1 y.1 := by
  unfold spliceD
  rw [dif_pos (isDyck_splice j hj x.2 y.2 h)]

lemma spliceD_involutive (j : ℕ) (hj : j ≤ 2 * n) {x y : DyckWordN n}
    (h : height n x.1 j = height n y.1 j) :
    spliceD j (spliceD j x y) (spliceD j y x) = x := by
  have h1 := spliceD_val j hj h
  have h2 := spliceD_val j hj h.symm
  have h3 : height n (spliceD j x y).1 j = height n (spliceD j y x).1 j := by
    rw [h1, h2, height_splice_le j j le_rfl, height_splice_le j j le_rfl, h]
  apply Subtype.ext
  rw [spliceD_val j hj h3, h1, h2]
  funext i
  simp only [spliceW]
  split_ifs <;> rfl

/-- The fibre of the height at cut `j`. -/
abbrev fib (n j : ℕ) (b : ℤ) : Finset (DyckWordN n) :=
  univ.filter fun x : DyckWordN n => height n x.1 j = b

/-- **Conditional independence of past and future given `H_j`.** -/
lemma ci (j m l : ℕ) (hj : j ≤ 2 * n) (hm : m ≤ j) (hl : j ≤ l) (b : ℤ)
    (F G : DyckWordN n → ℝ) (hF : Meas (fun y : DyckWordN n => height n y.1 m) F)
    (hG : Meas (fun y : DyckWordN n => height n y.1 l) G) :
    ((fib n j b).card : ℝ) * ∑ x ∈ fib n j b, F x * G x
      = (∑ x ∈ fib n j b, F x) * ∑ x ∈ fib n j b, G x := by
  set Φ := fib n j b with hΦ
  have hmemΦ : ∀ x, x ∈ Φ ↔ height n x.1 j = b := fun x => by simp [hΦ]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have lhs : ((Φ.card : ℝ)) * ∑ x ∈ Φ, F x * G x
      = ∑ p ∈ Φ ×ˢ Φ, F p.1 * G p.1 := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [lhs]
  symm
  refine Finset.sum_nbij' (fun p => (spliceD j p.1 p.2, spliceD j p.2 p.1))
    (fun p => (spliceD j p.1 p.2, spliceD j p.2 p.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product, hmemΦ, hmemΦ] at hp ⊢
    have hxy : height n p.1.1 j = height n p.2.1 j := by rw [hp.1, hp.2]
    rw [spliceD_val j hj hxy, spliceD_val j hj hxy.symm, height_splice_le j j le_rfl,
      height_splice_le j j le_rfl]
    exact hp
  · intro p hp
    rw [Finset.mem_product, hmemΦ, hmemΦ] at hp ⊢
    have hxy : height n p.1.1 j = height n p.2.1 j := by rw [hp.1, hp.2]
    rw [spliceD_val j hj hxy, spliceD_val j hj hxy.symm, height_splice_le j j le_rfl,
      height_splice_le j j le_rfl]
    exact hp
  · intro p hp
    rw [Finset.mem_product, hmemΦ, hmemΦ] at hp
    have hxy : height n p.1.1 j = height n p.2.1 j := by rw [hp.1, hp.2]
    exact Prod.ext (spliceD_involutive j hj hxy) (spliceD_involutive j hj hxy.symm)
  · intro p hp
    rw [Finset.mem_product, hmemΦ, hmemΦ] at hp
    have hxy : height n p.1.1 j = height n p.2.1 j := by rw [hp.1, hp.2]
    exact Prod.ext (spliceD_involutive j hj hxy) (spliceD_involutive j hj hxy.symm)
  · intro p hp
    rw [Finset.mem_product, hmemΦ, hmemΦ] at hp
    have hxy : height n p.1.1 j = height n p.2.1 j := by rw [hp.1, hp.2]
    have e1 : F (spliceD j p.1 p.2) = F p.1 := by
      apply hF
      show height n (spliceD j p.1 p.2).1 m = height n p.1.1 m
      rw [spliceD_val j hj hxy, height_splice_le j m hm]
    have e2 : G (spliceD j p.1 p.2) = G p.2 := by
      apply hG
      show height n (spliceD j p.1 p.2).1 l = height n p.2.1 l
      rw [spliceD_val j hj hxy, height_splice_ge j l hl, hxy]
      ring
    simp only [e1, e2]

/-- Fibrewise decomposition of a sum along the height at cut `j`. -/
lemma sum_by_height (j : ℕ) (F : DyckWordN n → ℝ) :
    ∑ x, F x = ∑ b ∈ univ.image (fun y : DyckWordN n => height n y.1 j),
      ∑ x ∈ fib n j b, F x :=
  (Finset.sum_fiberwise_of_maps_to
    (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x)) F).symm

lemma condAvg_on_fib (j : ℕ) (F : DyckWordN n → ℝ) {b : ℤ} {x : DyckWordN n}
    (hx : x ∈ fib n j b) :
    condAvg n (fun y : DyckWordN n => height n y.1 j) F x
      = (∑ y ∈ fib n j b, F y) / ((fib n j b).card : ℝ) := by
  have hxb : height n x.1 j = b := by simpa using hx
  simp only [condAvg, avgOn, hxb]

/-- **Markov property**, inner-product form: `⟨F, G⟩ = ⟨E[F | H_j], G⟩` for `F` a
function of `H_m` (`m ≤ j`) and `G` a function of `H_l` (`l ≥ j`). -/
lemma markov_inner (j m l : ℕ) (hj : j ≤ 2 * n) (hm : m ≤ j) (hl : j ≤ l)
    (F G : DyckWordN n → ℝ) (hF : Meas (fun y : DyckWordN n => height n y.1 m) F)
    (hG : Meas (fun y : DyckWordN n => height n y.1 l) G) :
    ∑ x, F x * G x = ∑ x, condAvg n (fun y : DyckWordN n => height n y.1 j) F x * G x := by
  rw [sum_by_height j, sum_by_height j
    (fun x => condAvg n (fun y : DyckWordN n => height n y.1 j) F x * G x)]
  refine Finset.sum_congr rfl fun b hb => ?_
  obtain ⟨x₀, -, hx₀⟩ := Finset.mem_image.mp hb
  have hpos : (0 : ℝ) < ((fib n j b).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨x₀, by simp [hx₀]⟩
  have hci := ci j m l hj hm hl b F G hF hG
  have hR : ∑ x ∈ fib n j b, condAvg n (fun y : DyckWordN n => height n y.1 j) F x * G x
      = (∑ y ∈ fib n j b, F y) / ((fib n j b).card : ℝ) * ∑ x ∈ fib n j b, G x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx => by rw [condAvg_on_fib j F hx]
  rw [hR]
  field_simp
  linarith

/-- **Markov property**: `E[E[G | H_{m+1}] | H_m] = E[G | H_m]` for `G` a function of
`H_l`, `m < l`. -/
lemma markov (m l : ℕ) (hml : m < l) (hl : l ≤ 2 * n) (G : DyckWordN n → ℝ)
    (hG : Meas (fun y : DyckWordN n => height n y.1 l) G) (x : DyckWordN n) :
    condAvg n (fun y : DyckWordN n => height n y.1 m)
        (condAvg n (fun y : DyckWordN n => height n y.1 (m + 1)) G) x
      = condAvg n (fun y : DyckWordN n => height n y.1 m) G x := by
  show avgOn n (univ.filter fun y : DyckWordN n => height n y.1 m = height n x.1 m)
      (condAvg n (fun y : DyckWordN n => height n y.1 (m + 1)) G)
    = avgOn n (univ.filter fun y : DyckWordN n => height n y.1 m = height n x.1 m) G
  simp only [avgOn]
  congr 1
  set a := height n x.1 m
  set I : DyckWordN n → ℝ := fun y => if height n y.1 m = a then 1 else 0 with hI
  have hImeas : Meas (fun y : DyckWordN n => height n y.1 m) I := by
    intro y z hyz; simp only [hI, hyz]
  have e : ∀ g : DyckWordN n → ℝ,
      ∑ y ∈ univ.filter (fun y : DyckWordN n => height n y.1 m = a), g y = ∑ y, I y * g y := by
    intro g
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun y _ => by simp only [hI]; split_ifs <;> ring
  rw [e, e, condAvg_selfAdj]
  exact (markov_inner (m + 1) m l (by omega) (by omega) (by omega) I G hImeas hG).symm

end ACF
end DyckCert
