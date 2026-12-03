module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MmxLean.B

noncomputable def b0 : ℝ := 1 / 20

/-- paper: thm:critical -/
theorem B5a {η : ℝ} (_hlo : b0 ≤ η) (hhi : η < 28 / 335) :
    (4 / 3) * (η - b0) < 3 * η / 4 ∧
    (7 / 6) * (η - b0) + 9 * η / 32 < 3 * η / 4 := by
  unfold b0
  constructor <;> linarith only [hhi]

/-- paper: thm:critical -/
theorem B5b {η : ℝ} (hlo : 0 < η) (_hhi : η < b0) :
    9 * η / 32 < 3 * η / 4 := by
  linarith only [hlo]

/-- paper: thm:critical -/
theorem B5c {η u : ℝ} (_hη : 0 ≤ η) (_hu : 0 ≤ u) (huη : u ≤ 9 * η / 8) :
    let k := (2 / 3) * max (η - b0) 0
    2 * k + max (u - k) 0 / 4 ≤
      max ((4 / 3) * max (η - b0) 0) ((7 / 6) * max (η - b0) 0 + 9 * η / 32) := by
  intro k
  rcases le_total u k with huk | hku
  · rw [max_eq_right (sub_nonpos.mpr huk)]
    refine le_trans ?_ (le_max_left _ _)
    dsimp only [k]
    linarith
  · rw [max_eq_left (sub_nonneg.mpr hku)]
    refine le_trans ?_ (le_max_right _ _)
    dsimp only [k]
    linarith only [huη]

/-- paper: thm:critical -/
theorem B5d :
    (2 / 5 : ℝ) - (28 / 335) / 4 = 127 / 335 ∧
    (5 / 2 : ℝ) + 5 * (7 / 335) / 2 = 171 / 67 ∧
    (112 / 67) * b0 = 28 / 335 := by
  norm_num [b0]

end MmxLean.B
