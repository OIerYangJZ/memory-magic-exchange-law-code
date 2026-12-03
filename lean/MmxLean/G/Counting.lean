module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

public section

namespace MmxLean.G

open MeasureTheory Real
open Set hiding range
open Finset hiding Icc
open scoped NNReal

/-- paper: cor:frequency -/
theorem G4_counterexample {c B : ℝ} (h : c * B ≤ 0) :
    let S := Icc (0 : ℝ) 1
    let J := fun _ : ℕ => S
    S ⊆ Icc 0 (2 * π) ∧ volume.real S ≤ 1 ∧
      (↑(range 1) : Set ℕ).PairwiseDisjoint J ∧
      (∀ i ∈ range 1, MeasurableSet (J i) ∧ J i ⊆ S ∧ c * B ≤ volume.real (J i)) ∧
      ¬ (1 : ℝ) ≤ 1 / (c * B) := by
  dsimp only
  refine ⟨Icc_subset_Icc le_rfl (by linarith only [Real.pi_gt_three]), ?_,
    ?_, ?_, not_le.mpr ((div_nonpos_of_nonneg_of_nonpos zero_le_one h).trans_lt zero_lt_one)⟩
  · norm_num [Real.volume_real_Icc]
  · simp
  · intro i _
    exact ⟨measurableSet_Icc, Subset.rfl, h.trans measureReal_nonneg⟩

/-- paper: cor:frequency -/
theorem G4 {k : ℕ} {c B M : ℝ} {S : Set ℝ} (J : ℕ → Set ℝ)
    (hS : S ⊆ Icc 0 (2 * π)) (hM : volume.real S ≤ M) (hpos : 0 < c * B)
    (hmeas : ∀ i ∈ range k, MeasurableSet (J i))
    (hdisj : (↑(range k) : Set ℕ).PairwiseDisjoint J)
    (hsub : ∀ i ∈ range k, J i ⊆ S) (hlen : ∀ i ∈ range k, c * B ≤ volume.real (J i)) :
    (k : ℝ) ≤ M / (c * B) := by
  have hfin : volume S ≠ ⊤ := measure_ne_top_of_subset hS (Real.volume_Icc ▸ ENNReal.ofReal_ne_top)
  apply (le_div_iff₀ hpos).mpr
  calc
    (k : ℝ) * (c * B) = ∑ _i ∈ range k, c * B := by simp
    _ ≤ ∑ i ∈ range k, volume.real (J i) := sum_le_sum hlen
    _ = volume.real (⋃ i ∈ range k, J i) := (measureReal_biUnion_finset hdisj hmeas
      (fun i hi => measure_ne_top_of_subset (hsub i hi) hfin)).symm
    _ ≤ volume.real S := measureReal_mono (iUnion₂_subset hsub) hfin
    _ ≤ M := hM

/-- paper: prop:sections -/
theorem G5 {ι : Type*} [Fintype ι] (x : ι → ℝ≥0) {P : ℝ≥0} {k : ℝ}
    (hcard : (Fintype.card ι : ℝ≥0) ≤ P) (hk₁ : 1 ≤ k) (hk₄ : k ≤ 4) :
    ∑ i, x i ^ k ≤ P ^ (1 - k / 4) * (∑ i, x i ^ 4) ^ (k / 4) := by
  have h := NNReal.lyapunov_inequality Finset.univ (fun _ : ι => 1) x
    (p := 0) (q := 4) (θ := 1 - k / 4) (by norm_num) (by norm_num)
    (by linarith) (by linarith)
  have hθ : 1 - (1 - k / 4) = k / 4 := by ring
  have hk : (1 - k / 4) * 0 + k / 4 * 4 = k := by ring
  simp only [hθ, hk, one_mul, NNReal.rpow_zero, Finset.sum_const, Finset.card_univ,
    Nat.smul_one_eq_cast, NNReal.rpow_ofNat] at h
  exact h.trans (mul_le_mul_of_nonneg_right (NNReal.rpow_le_rpow hcard (by linarith)) zero_le)

/-- paper: prop:sections -/
theorem G5_range (x : ℕ → ℝ≥0) {n : ℕ} {P : ℝ≥0} {k : ℝ}
    (hcard : (n : ℝ≥0) ≤ P) (hk₁ : 1 ≤ k) (hk₄ : k ≤ 4) :
    ∑ i ∈ range n, x i ^ k ≤ P ^ (1 - k / 4) * (∑ i ∈ range n, x i ^ 4) ^ (k / 4) := by
  rw [sum_range, sum_range]
  exact G5 (fun i : Fin n => x i) (by simpa only [Fintype.card_fin] using hcard) hk₁ hk₄

end MmxLean.G
