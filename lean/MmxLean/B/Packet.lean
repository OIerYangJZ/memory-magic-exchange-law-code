module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

public section

namespace MmxLean.B

/-- paper: prop:packet -/
theorem B1 (u v w T m : ℝ) (hw : 0 ≤ w) (hwv : w ≤ v) (hvu : v ≤ u)
    (hT : 2 * u + v + w ≤ T) (hm : 6 ≤ m) :
    u / 4 ≤ T / 4 ∧
    (u + w) / 2 ≤ T / 4 ∧
    min (w + u / 4)
      (max ((u + v) / Real.sqrt m) ((u + v) / (2 * Real.sqrt m) + u / 4)) ≤ T / 4 := by
  refine ⟨by linarith, by linarith, ?_⟩
  by_cases h : 3 * w ≤ u + v
  · exact (min_le_left _ _).trans (by linarith)
  · have hs : 12 / 5 ≤ Real.sqrt m :=
      Real.le_sqrt_of_sq_le (by linarith only [hm])
    have huv : 0 ≤ u + v := by linarith
    have hfirst := div_le_div_of_nonneg_left huv (by norm_num : (0 : ℝ) < 12 / 5) hs
    have hsecond := div_le_div_of_nonneg_left huv (by norm_num : (0 : ℝ) < 4)
      (by linarith only [hs] : 4 ≤ 2 * Real.sqrt m)
    apply (min_le_right _ _).trans
    exact max_le (by linarith only [hfirst, hT, hvu, h, huv])
      (by linarith only [hsecond, hT, hw])

end MmxLean.B
