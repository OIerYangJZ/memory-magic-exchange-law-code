module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MmxLean.G

open Real
open scoped Matrix.Norms.L2Operator

noncomputable def tubeMatrix (B φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cos φ, -B * sin φ; B⁻¹ * sin φ, cos φ]

/-- paper: lem:minima -/
private theorem tubeMatrix_norm_le {B φ C : ℝ} (hB : 0 < B) (hB₁ : B ≤ 1)
    (hφ : |φ| ≤ C * B) : ‖tubeMatrix B φ‖ ≤ 1 + 2 * C := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg φ).trans hφ) hB
  have hsin : |sin φ| ≤ C * B := abs_sin_le_abs.trans hφ
  have hu : |(-B) * sin φ| ≤ C := by
    rw [abs_mul, abs_neg, abs_of_pos hB]
    exact (mul_le_of_le_one_left (abs_nonneg _) hB₁).trans
      (hsin.trans (mul_le_of_le_one_right hC hB₁))
  have hv : |B⁻¹ * sin φ| ≤ C := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hB), ← div_eq_inv_mul, div_le_iff₀ hB]
    exact hsin
  let D : Matrix (Fin 2) (Fin 2) ℝ := !![0, -B * sin φ; B⁻¹ * sin φ, 0]
  have hsplit : tubeMatrix B φ = cos φ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + D := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tubeMatrix, D]
  have hD : ‖D‖ ≤ 2 * C := by
    apply (Matrix.l2_opNorm_le_frobenius_norm D).trans
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
    refine ⟨by linarith only [hC], ?_⟩
    simp only [Fin.sum_univ_two, Real.rpow_two, Real.norm_eq_abs]
    change (|0| ^ 2 + |(-B) * sin φ| ^ 2) + (|B⁻¹ * sin φ| ^ 2 + |0| ^ 2) ≤ (2 * C) ^ 2
    rw [abs_zero]
    nlinarith only [pow_le_pow_left₀ (abs_nonneg _) hu 2,
      pow_le_pow_left₀ (abs_nonneg _) hv 2, sq_nonneg C]
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ hD)
  simpa only [norm_smul, norm_one, mul_one, Real.norm_eq_abs] using abs_cos_le_one φ

/-- paper: lem:minima -/
theorem G3 {B φ C : ℝ} (hB : 0 < B) (hB₁ : B ≤ 1) (hφ : |φ| ≤ C * B) :
    ‖tubeMatrix B φ‖ ≤ 1 + 2 * C ∧ ‖(tubeMatrix B φ)⁻¹‖ ≤ 1 + 2 * C := by
  have hdet : (tubeMatrix B φ).det = 1 := by
    rw [tubeMatrix, Matrix.det_fin_two_of]
    field_simp [hB.ne']
    nlinarith only [sin_sq_add_cos_sq φ, congrArg (fun z : ℝ => B * z) (sin_sq_add_cos_sq φ)]
  have hinv : (tubeMatrix B φ)⁻¹ = tubeMatrix B (-φ) := by
    rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul, tubeMatrix, Matrix.adjugate_fin_two_of]
    simp [tubeMatrix]
  rw [hinv]
  exact ⟨tubeMatrix_norm_le hB hB₁ hφ, tubeMatrix_norm_le hB hB₁ (by simpa using hφ)⟩

end MmxLean.G
