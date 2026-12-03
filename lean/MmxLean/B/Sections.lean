module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

public section

namespace MmxLean.B

variable {A g u ξ y p X : ℝ}

local notation "H" => (8 - 5 * A)
local notation "B" => (max (A - g - u - ξ) 0)

/-- paper: prop:sections -/
theorem B2_g_add (huξ : u ≤ ξ) (hgA : g ≤ A - 2 * u) :
    g + B ≤ A - 2 * u := by
  have hB : B ≤ A - 2 * u - g := max_le (by linarith only [huξ]) (by linarith only [hgA])
  linarith only [hB]

/-- paper: prop:sections -/
theorem B2_two_g_sub_add (huξ : u ≤ ξ) (hgA : g ≤ A - 2 * u) :
    2 * g - A + B ≤ A - 4 * u := by
  linarith only [B2_g_add huξ hgA, hgA]

/-- paper: prop:sections -/
theorem B2 (hξ : 0 ≤ ξ) (_hu : 0 ≤ u) (huξ : u ≤ ξ) (_hg : 0 ≤ g)
    (hgA : g ≤ A - 2 * u) (hy : 0 ≤ y) (hy' : y ≤ 6 - 4 * A + g + 3 * u - 3 * p)
    (hp : H + 3 * ξ ≤ 4 * p) :
    B + 4 * p ≤ A + H + 2 * ξ ∧
    (p ≤ 1 + (1 - A + u) + X - y →
      (2 * y - X) + B + 4 * p ≤ A + H + 2 * ξ) ∧
    (2 * p ≤ 2 + (1 - A + u) + (1 - A) + X - y →
      (3 * y - g - X) + B + 4 * p ≤ A + H + 2 * ξ) ∧
    (4 * y - 2 * g) + B + 4 * p ≤ A + H + 2 * ξ := by
  have hgB := B2_g_add huξ hgA
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hy, hy', hgB, hgA, huξ, hξ]
  · intro hd₂
    linarith only [hd₂, hy', hgB, huξ]
  · intro hd₃
    linarith only [hd₃, hy', hp, hgB, huξ]
  · linarith only [hy', hp, B2_two_g_sub_add huξ hgA, huξ]

/-- paper: prop:sections -/
theorem B3 (hAg : A < g) (hξ : 0 ≤ ξ) (hy : 0 ≤ y)
    (hy' : y ≤ 6 - 3 * g - 3 * p) (hp : H + 3 * ξ ≤ 4 * p) :
    4 * p ≤ A + H + 2 * ξ ∧
    (p ≤ 1 + (1 - g) + X - y →
      (2 * y - X) + 4 * p ≤ A + H + 2 * ξ) ∧
    (2 * p ≤ 2 + 2 * (1 - g) + X - y →
      (3 * y - A - X) + 4 * p ≤ A + H + 2 * ξ) ∧
    (4 * y - 2 * A) + 4 * p ≤ A + H + 2 * ξ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hy, hy', hAg, hξ]
  · intro hd₂
    linarith only [hd₂, hy', hAg, hξ]
  · intro hd₃
    linarith only [hd₃, hy', hp, hAg, hξ]
  · linarith only [hy', hp, hAg, hξ]

end MmxLean.B
