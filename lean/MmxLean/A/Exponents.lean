module

public import MmxLean.A.Counts
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace MmxLean.A

noncomputable def ξD (A : ℝ) (D : ℕ) : ℝ := 2 * A - 3 - (A - 1) / (D + 2)

/-- paper: lem:aux -/
theorem exponent_identity (A ξ : ℝ) (D : ℕ) :
    2 * (3 * (L D : ℝ) + I D) - (A - ξ) * (2 * L D + I D) - 2 * A * L D =
      I D * ((D : ℝ) + 2) * (ξ - ξD A D) := by
  have hL : 2 * (L D : ℝ) = (D + 1 : ℝ) * I D := by exact_mod_cast twice_L D
  have hD : (D : ℝ) + 2 ≠ 0 := by positivity
  rw [show (L D : ℝ) = ((D : ℝ) + 1) * I D / 2 by linarith]
  unfold ξD
  field_simp
  ring

/-- paper: lem:aux -/
theorem exponent_negative (A ξ : ℝ) (D : ℕ) (hD : 1 ≤ D) (hξ : ξ < ξD A D) :
    2 * (3 * (L D : ℝ) + I D) - (A - ξ) * (2 * L D + I D) - 2 * A * L D < 0 := by
  rw [exponent_identity]
  have hI : 0 < (I D : ℝ) := by exact_mod_cast (Nat.choose_pos (show 3 ≤ D + 2 by omega))
  exact mul_neg_of_pos_of_neg (mul_pos hI (by positivity)) (sub_neg.mpr hξ)

/-- paper: eq:long-upper -/
theorem long_upper (a b : ℝ) (D : ℕ) :
    (1 / 4 : ℝ) * I D * (D + 2) * (4 * b - ξD (4 * a) D) =
      I D * (((D : ℝ) + 2) * (b - (2 * a - 3 / 4)) + a - 1 / 4) := by
  have hD : (D : ℝ) + 2 ≠ 0 := by positivity
  unfold ξD
  field_simp
  ring

def I' (D : ℕ) : ℕ := (D + 1).choose 2

def L' (D : ℕ) : ℕ := (D + 2).choose 3 + (D + 1).choose 3

/-- paper: lem:large-sections -/
theorem three_L' (D : ℕ) : 3 * L' D = (2 * D + 1) * I' D := by
  unfold L' I'
  have h₁ := Nat.add_one_mul_choose_eq (D + 1) 2
  have h₂ := Nat.choose_succ_succ (D + 1) 2
  nlinarith only [h₁, h₂]

/-- paper: lem:large-sections -/
private theorem eventually_mul_gt (m c : ℝ) (hm : 0 < m) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c < m * n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (c / m)
  refine ⟨N, fun n hn => ?_⟩
  have h : c / m < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  simpa [mul_comm] using (div_lt_iff₀ hm).mp h

/-- paper: lem:large-sections -/
theorem large_sections (A ξ : ℝ) (hA : 4 - 3 * A + 2 * ξ < 0) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      (4 - 3 * A + 2 * ξ) * L' D + (2 - A + ξ) * I' D < 0 := by
  let u := 4 - 3 * A + 2 * ξ
  let v := 2 - A + ξ
  change u < 0 at hA
  obtain ⟨N, hN⟩ := eventually_mul_gt (-2 * u) (u + 3 * v) (by linarith)
  refine ⟨N + 1, fun D hD => ?_⟩
  have hcoef : u * (2 * (D : ℝ) + 1) + 3 * v < 0 := by
    linarith [hN D (by omega)]
  have hI : 0 < (I' D : ℝ) := by
    exact_mod_cast (Nat.choose_pos (show 2 ≤ D + 1 by omega))
  have hL : 3 * (L' D : ℝ) = (2 * (D : ℝ) + 1) * I' D := by exact_mod_cast three_L' D
  change u * L' D + v * I' D < 0
  rw [show (L' D : ℝ) = (2 * (D : ℝ) + 1) * I' D / 3 by linarith]
  nlinarith only [mul_neg_of_neg_of_pos hcoef hI]

/-- paper: lem:rich -/
theorem exists_degree (κ β γ : ℝ) (hκ : κ > (2 / 3) * β) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      κ * (3 * (d : ℝ) + 5) / 2 > (d + 2) * β + γ := by
  obtain ⟨N, hN⟩ := eventually_mul_gt (3 * κ / 2 - β) (2 * β + γ - 5 * κ / 2)
    (by linarith)
  exact ⟨N, fun d hd => by linarith [hN d hd]⟩

end MmxLean.A
