module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

public section

namespace MmxLean.G

open Real

/-- paper: eq:local-coords -/
theorem G1 (q : EuclideanSpace ℝ (Fin 4)) (hq : ‖q‖ = 1)
    {ρ θ θ₀ y₁ y₂ e lam : ℝ} (hρ : ρ = ‖!₂[q 0, q 1]‖)
    (hcoords : q = !₂[ρ * cos θ, ρ * sin θ, y₁, y₂])
    (hangle : |θ - θ₀| ≤ lam) (_hlam : lam ≤ 1 / 2)
    (hy : ‖!₂[y₁, y₂]‖ ≤ e) (_he : e ≤ lam) :
    let r := ρ * cos (θ - θ₀) - 1
    let v := ρ * sin (θ - θ₀)
    (-(e ^ 2 + lam ^ 2) ≤ r ∧ r ≤ 0) ∧ |v| ≤ lam ∧
      v ^ 2 = -2 * r - r ^ 2 - y₁ ^ 2 - y₂ ^ 2 := by
  dsimp only
  have hρ₀ : 0 ≤ ρ := hρ ▸ norm_nonneg _
  have hq₂ := EuclideanSpace.real_norm_sq_eq q
  rw [hq, hcoords, Fin.sum_univ_four] at hq₂
  change (1 : ℝ) ^ 2 = (ρ * cos θ) ^ 2 + (ρ * sin θ) ^ 2 + y₁ ^ 2 + y₂ ^ 2 at hq₂
  have hunit : ρ ^ 2 + y₁ ^ 2 + y₂ ^ 2 = 1 := by
    nlinarith only [hq₂, congrArg (fun z : ℝ => ρ ^ 2 * z) (sin_sq_add_cos_sq θ)]
  have hρ₁ : ρ ≤ 1 := (sq_le_sq₀ hρ₀ zero_le_one).mp (by
    nlinarith only [hunit, sq_nonneg y₁, sq_nonneg y₂])
  have hy₂ := pow_le_pow_left₀ (norm_nonneg _) hy 2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hy₂
  change y₁ ^ 2 + y₂ ^ 2 ≤ e ^ 2 at hy₂
  have hradius : 1 - ρ ≤ e ^ 2 := by
    nlinarith only [hunit, hy₂, mul_nonneg hρ₀ (sub_nonneg.mpr hρ₁)]
  have hangle₂ := pow_le_pow_left₀ (abs_nonneg _) hangle 2
  rw [sq_abs] at hangle₂
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · nlinarith only [hradius, hangle₂, sq_nonneg lam, one_sub_sq_div_two_le_cos (x := θ - θ₀),
      mul_le_of_le_one_left (sub_nonneg.mpr (cos_le_one (θ - θ₀))) hρ₁]
  · linarith only [(mul_le_of_le_one_right hρ₀ (cos_le_one (θ - θ₀))).trans hρ₁]
  · rw [abs_mul, abs_of_nonneg hρ₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) hρ₁).trans (abs_sin_le_abs.trans hangle)
  · nlinarith only [hunit, congrArg (fun z : ℝ => ρ ^ 2 * z) (sin_sq_add_cos_sq (θ - θ₀))]

end MmxLean.G
