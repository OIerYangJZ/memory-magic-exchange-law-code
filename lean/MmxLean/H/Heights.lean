module

public import Mathlib.NumberTheory.Zsqrtd.ToReal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace MmxLean.H

noncomputable section

abbrev Z2 := Zsqrtd 2

def σp : Z2 →+* ℝ := Zsqrtd.toReal (by decide)

def σm : Z2 →+* ℝ := σp.comp (starRingEnd Z2)

def u : Z2ˣ where
  val := 1 + Zsqrtd.sqrtd
  inv := -1 + Zsqrtd.sqrtd
  val_inv := by decide
  inv_val := by decide

def placeVector {n : ℕ} (σ : Z2 →+* ℝ) (v : Fin n → Z2) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (σ ∘ v)

def height {n : ℕ} (v : Fin n → Z2) : ℝ := ‖placeVector σp v‖ * ‖placeVector σm v‖

/-- paper: (H2) -/
theorem two_nonsquare (z : ℤ) : 2 ≠ z * z := by
  intro h
  rcases le_or_gt z 0 with hz | hz
  · by_cases h' : z ≤ -2
    · nlinarith [mul_nonneg (show 0 ≤ -z - 2 by omega) (show 0 ≤ -z by omega)]
    · interval_cases z <;> norm_num at h
  · by_cases h' : 2 ≤ z
    · nlinarith [mul_nonneg (show 0 ≤ z - 2 by omega) hz.le]
    · interval_cases z
      norm_num at h

/-- paper: (H2) -/
theorem embedding_norm (z : Z2) : σp z * σm z = (z.norm : ℝ) := by
  change σp z * σp (star z) = _
  rw [← map_mul, ← Zsqrtd.norm_eq_mul_conj, map_intCast]

/-- paper: (H2) -/
theorem norm_gap {z : Z2} (hz : z ≠ 0) : 1 ≤ |σp z| * |σm z| := by
  rw [← abs_mul, embedding_norm, ← Int.cast_abs]
  have hn : z.norm ≠ 0 := mt (Zsqrtd.norm_eq_zero two_nonsquare z).mp hz
  exact_mod_cast (show (1 : ℤ) ≤ |z.norm| by have := abs_pos.mpr hn; omega)

/-- paper: (H2) -/
theorem H2 {n : ℕ} {v : Fin n → Z2} (hv : v ≠ 0) : 1 ≤ height v := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by simpa [funext_iff] using hv
  refine (norm_gap hj).trans (mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _))
  · exact PiLp.norm_apply_le (placeVector σp v) j
  · exact PiLp.norm_apply_le (placeVector σm v) j

/-- paper: (H1) -/
private theorem placeVector_smul_norm {n : ℕ} (σ : Z2 →+* ℝ) (e : Z2ˣ) (v : Fin n → Z2) :
    ‖placeVector σ (e • v)‖ = |σ e| * ‖placeVector σ v‖ := by
  have he : placeVector σ (e • v) = σ e • placeVector σ v := by
    ext i
    exact map_mul σ (e : Z2) (v i)
  rw [he, norm_smul, Real.norm_eq_abs]

/-- paper: (H1) -/
private theorem place_zpow (σ : Z2 →+* ℝ) (k : ℤ) : σ ↑(u ^ k) = σ u ^ k :=
  (σ.toMonoidHom.comp (Units.coeHom Z2)).map_zpow u k

/-- paper: (H1) -/
theorem H1 {n : ℕ} (v : Fin n → Z2) :
    IsUnit (u : Z2) ∧ σp u * σm u = -1 ∧ (v ≠ 0 → ∃ k : ℤ,
      ‖placeVector σp (u ^ k • v)‖ ≤ 2 * Real.sqrt (height v) ∧
      ‖placeVector σm (u ^ k • v)‖ ≤ 2 * Real.sqrt (height v) ∧
      height (u ^ k • v) = height v) := by
  have hu : σp u * σm u = -1 := (embedding_norm u).trans (by norm_num [u, Zsqrtd.norm])
  refine ⟨u.isUnit, hu, fun hv ↦ ?_⟩
  have hp : σp u = 1 + Real.sqrt 2 := by norm_num [σp, Zsqrtd.toReal, u]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hbase : 1 < σp u := by simp [hp]
  have hfour : σp u ≤ 4 := by rw [hp]; nlinarith
  have hheight : 0 < height v := lt_of_lt_of_le zero_lt_one (H2 hv)
  have hroot := Real.sqrt_pos.2 hheight
  have hprod := Real.sq_sqrt hheight.le
  have hplus : 0 < ‖placeVector σp v‖ := by
    exact pos_of_mul_pos_left hheight (norm_nonneg (placeVector σm v))
  obtain ⟨k, hlo, hhi⟩ := exists_mem_Ico_zpow (div_pos (mul_pos zero_lt_two hroot) hplus) hbase
  have hpos := zpow_pos (zero_lt_one.trans hbase) k
  have hsmall : σp u ^ k * ‖placeVector σp v‖ ≤ 2 * Real.sqrt (height v) :=
    (le_div_iff₀ hplus).mp hlo
  rw [zpow_add_one₀ (ne_of_gt (zero_lt_one.trans hbase))] at hhi
  have hlarge : 2 * Real.sqrt (height v) < (σp u ^ k * ‖placeVector σp v‖) * 4 := calc
    _ < (σp u ^ k * σp u) * ‖placeVector σp v‖ := (div_lt_iff₀ hplus).mp hhi
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hfour (mul_nonneg hpos.le hplus.le)]
  have hunit : |σp ↑(u ^ k)| * |σm ↑(u ^ k)| = 1 := by
    rw [place_zpow, place_zpow, ← abs_mul, ← mul_zpow, hu, abs_zpow]
    simp
  have hinv : height (u ^ k • v) = height v := by
    unfold height
    rw [placeVector_smul_norm, placeVector_smul_norm, mul_mul_mul_comm, hunit, one_mul]
  have hnew : ‖placeVector σp (u ^ k • v)‖ = σp u ^ k * ‖placeVector σp v‖ := by
    rw [placeVector_smul_norm, place_zpow, abs_of_pos hpos]
  refine ⟨k, hnew ▸ hsmall, ?_, hinv⟩
  change ‖placeVector σp (u ^ k • v)‖ * ‖placeVector σm (u ^ k • v)‖ = height v at hinv
  apply le_of_mul_le_mul_left (a := ‖placeVector σp (u ^ k • v)‖)
  · rw [hinv, hnew]
    nlinarith only [hprod, mul_le_mul_of_nonneg_right hlarge.le hroot.le]
  · rw [hnew]
    positivity

def embeddingBox (X Y : ℝ) : Set Z2 := {z | |σp z| ≤ X ∧ |σm z| ≤ Y}

/-- paper: (H3) -/
theorem H3 {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    (embeddingBox X Y).Finite ∧ (Nat.card (embeddingBox X Y) : ℝ) ≤ 1 + 16 * X * Y := by
  let t (z : embeddingBox X Y) := (σp z + X) * (2 * Y)
  have ht (z : embeddingBox X Y) : 0 ≤ t z :=
    mul_nonneg (by linarith only [(abs_le.mp z.property.1).1]) (by positivity)
  let f (z : embeddingBox X Y) : Fin (⌊4 * X * Y⌋₊ + 1) :=
    ⟨⌊t z⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (by
      dsimp [t]
      nlinarith only [mul_le_mul_of_nonneg_right (abs_le.mp z.property.1).2 hY.le]))⟩
  have hf : Function.Injective f := by
    intro z w h
    have he : ⌊t z⌋₊ = ⌊t w⌋₊ := congrArg Fin.val h
    have hz := (Nat.floor_eq_iff (ht z)).mp he
    have hw := Nat.lt_floor_add_one (t w)
    have hw' := Nat.floor_le (ht w)
    have hdist : |t z - t w| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    apply Subtype.ext
    by_contra hne
    have hg := norm_gap (sub_ne_zero.mpr hne)
    rw [map_sub, map_sub] at hg
    have hm : |σm z - σm w| ≤ 2 * Y :=
      (abs_sub _ _).trans (by linarith only [z.property.2, w.property.2])
    have heq : t z - t w = (σp z - σp w) * (2 * Y) := by dsimp [t]; ring
    rw [heq, abs_mul, abs_of_pos (by positivity : 0 < 2 * Y)] at hdist
    exact (not_lt_of_ge (hg.trans (mul_le_mul_of_nonneg_left hm (abs_nonneg _)))) hdist
  have := Finite.of_injective f hf
  refine ⟨Set.toFinite _, ?_⟩
  have hc : Nat.card (embeddingBox X Y) ≤ ⌊4 * X * Y⌋₊ + 1 := by
    simpa using Nat.card_le_card_of_injective f hf
  have hb := Nat.floor_le (by positivity : 0 ≤ 4 * X * Y)
  have hc' : (Nat.card (embeddingBox X Y) : ℝ) ≤ (⌊4 * X * Y⌋₊ : ℝ) + 1 := by exact_mod_cast hc
  nlinarith only [hc', hb, mul_nonneg hX.le hY.le]

end

end MmxLean.H
