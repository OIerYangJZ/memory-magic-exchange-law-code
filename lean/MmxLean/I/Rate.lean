module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MmxLean.I

open Finset

noncomputable section

def profileSum (n : ℕ → ℝ) (s : ℝ) (N : ℕ) : ℝ :=
  ∑ τ ∈ range (N + 1), n τ * (2 : ℝ) ^ (-s * (τ : ℝ))

/-- paper: thm:rate10641 -/
theorem I4_assembly {B T m Z s α : ℝ} (hs : s = 1 / α) (hspos : 0 < s)
    (hB : B ≤ s * T + m * (1 + Real.logb 2 Z)) :
    α * (B - m * (1 + Real.logb 2 Z)) ≤ T := by
  subst s
  have hα : 0 < α := by simpa using hspos
  have hdiv : B - m * (1 + Real.logb 2 Z) ≤ T / α := by
    rw [div_eq_inv_mul]
    simpa only [one_div, sub_le_iff_le_add] using hB
  simpa only [mul_comm α] using (le_div_iff₀ hα).1 hdiv

/-- paper: thm:rate10641 -/
theorem I4_assembly_bound_counterexample :
    ∃ B T m Z s α A₀ : ℝ, s = 1 / α ∧ 0 < s ∧
      B ≤ s * T + m * (1 + Real.logb 2 Z) ∧ Real.logb 2 Z ≤ A₀ ∧
      ¬ α * (B - m * (1 + A₀)) ≤ T := by
  exact ⟨-1, 0, -1, 1, 1, 1, 1, by norm_num⟩

/-- paper: thm:rate10641 -/
theorem I4_assembly_bound {B T m Z s α A₀ : ℝ} (hm : 0 ≤ m)
    (hs : s = 1 / α) (hspos : 0 < s) (hB : B ≤ s * T + m * (1 + Real.logb 2 Z))
    (hZ : Real.logb 2 Z ≤ A₀) : α * (B - m * (1 + A₀)) ≤ T := by
  have hα : 0 < α := by simpa [hs] using hspos
  refine le_trans ?_ (I4_assembly hs hspos hB)
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (add_le_add_right hZ 1) hm) B) hα.le

/-- paper: thm:rate10641 -/
theorem I4_assembly_nat (m : ℕ) {B T Z s α : ℝ} (hs : s = 1 / α) (hspos : 0 < s)
    (hB : B ≤ s * T + m * (1 + Real.logb 2 Z)) :
    α * (B - m * (1 + Real.logb 2 Z)) ≤ T ∧
      ∀ A₀ A : ℝ, Real.logb 2 Z ≤ A₀ → A = 1 + A₀ → α * (B - m * A) ≤ T := by
  refine ⟨I4_assembly hs hspos hB, ?_⟩
  rintro A₀ _ hZ rfl
  exact I4_assembly_bound (Nat.cast_nonneg m) hs hspos hB hZ

/-- paper: thm:rate10641 -/
theorem I5_profile_sum (n : ℕ → ℝ) (N : ℕ) {f ε C s : ℝ} (hgap : f + ε < s)
    (hn : ∀ τ ≤ N, n τ ≤ (2 : ℝ) ^ (f * τ + ε * τ + C)) :
    profileSum n s N ≤ (2 : ℝ) ^ C / (1 - (2 : ℝ) ^ (-(s - f - ε))) := by
  let r := (2 : ℝ) ^ (-(s - f - ε))
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr' : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeom : ∑ τ ∈ range (N + 1), r ^ τ ≤ 1 / (1 - r) := by
    simpa only [Nat.Ico_zero_eq_range, pow_zero] using
      (geom_sum_Ico_le_of_lt_one (m := 0) (n := N + 1) hr.le hr')
  calc
    profileSum n s N ≤ ∑ τ ∈ range (N + 1), (2 : ℝ) ^ C * r ^ τ := by
      apply sum_le_sum
      intro τ hτ
      refine (mul_le_mul_of_nonneg_right (hn τ (by simpa using hτ))
        (Real.rpow_nonneg (by norm_num) _)).trans_eq ?_
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    _ = (2 : ℝ) ^ C * (∑ τ ∈ range (N + 1), r ^ τ) := (mul_sum ..).symm
    _ ≤ (2 : ℝ) ^ C * (1 / (1 - r)) :=
      mul_le_mul_of_nonneg_left hgeom (Real.rpow_nonneg (by norm_num) _)
    _ = _ := by dsimp [r]; ring

end

end MmxLean.I
