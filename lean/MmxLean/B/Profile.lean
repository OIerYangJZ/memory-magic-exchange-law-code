module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace MmxLean.B

/-- paper: thm:profile -/
theorem B4_profile (A ξ : ℝ) :
    let s := 8 - 5 * A + 3 * ξ
    A - ξ + s / 4 = (8 - A) / 4 - ξ / 4 := by
  dsimp only
  ring

/-- paper: cor:profile-fixed -/
theorem B4_fixed (A : ℝ) :
    A - (2 * A - 3) + (8 - 5 * A + 3 * (2 * A - 3)) / 4 = (11 - 3 * A) / 4 := by
  calc
    _ = (8 - A) / 4 - (2 * A - 3) / 4 := B4_profile A (2 * A - 3)
    _ = _ := by ring

/-- paper: cor:profile-fixed -/
theorem B4_fixed_exponent {A c : ℝ} (hA : A = 4 * c) :
    (11 - 3 * A) / 16 = 11 / 16 - 3 * c / 4 := by
  rw [hA]
  ring

/-- paper: cor:profile-fixed -/
theorem B4_fixed_threshold (c : ℝ) :
    11 / 16 - 3 * c / 4 < c ↔ 11 / 28 < c := by
  constructor <;> intro h <;> linarith

/-- paper: thm:profile -/
theorem B4_scale_range {A : ℝ} (hA : 3 / 2 < A) (hA' : A < 2) :
    max 0 ((5 * A - 8) / 3) < 2 * A - 3 ∧ 2 * A - 3 < (3 * A - 4) / 2 := by
  exact ⟨max_lt (by linarith) (by linarith), by linarith⟩

/-- paper: thm:profile -/
theorem B4_section_range {A ξ : ℝ} (_hA : 3 / 2 < A) (hA' : A < 2)
    (_hξ : 0 < ξ) (hξ' : ξ < (3 * A - 4) / 2) :
    2 * ξ < A ∧ 1 < A - ξ := by
  constructor <;> linarith

end MmxLean.B
