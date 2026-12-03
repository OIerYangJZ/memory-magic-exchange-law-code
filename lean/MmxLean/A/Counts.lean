module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace MmxLean.A

open Finset

def h (D : ℕ) : ℕ := ∑ d ∈ range (D + 1), (d + 1) ^ 2

def I (D : ℕ) : ℕ := (D + 2).choose 3

def L (D : ℕ) : ℕ := (D + 3).choose 4 + (D + 2).choose 4

def S (D : ℕ) : ℕ := ∑ r ∈ range (D + 1), r * (r + 1) ^ 2

/-- paper: lem:aux -/
theorem twice_choose_two (n : ℕ) : 2 * (n + 1).choose 2 = n * (n + 1) := by
  simpa [mul_comm] using (Nat.add_one_mul_choose_eq n 1).symm

/-- paper: lem:aux -/
theorem six_choose_three (n : ℕ) : 6 * (n + 2).choose 3 = n * (n + 1) * (n + 2) := by
  have h₃ := Nat.add_one_mul_choose_eq (n + 1) 2
  have h₂ := congrArg (fun x : ℕ => x * (n + 2)) (twice_choose_two n)
  nlinarith only [h₂, h₃]

/-- paper: lem:aux -/
theorem choose_two_sum (d : ℕ) :
    (d + 2).choose 2 + (d + 1).choose 2 = (d + 1) ^ 2 := by
  nlinarith only [twice_choose_two d, twice_choose_two (d + 1)]

/-- paper: lem:aux -/
theorem h_eq_choose (D : ℕ) : h D = (D + 3).choose 3 + (D + 2).choose 3 := by
  induction D with
  | zero => decide
  | succ D ih =>
    change (∑ d ∈ range ((D + 1) + 1), (d + 1) ^ 2) = _
    rw [sum_range_succ]
    change h D + (D + 1 + 1) ^ 2 = _
    rw [ih, ← choose_two_sum (D + 1)]
    calc
      _ = ((D + 3).choose 2 + (D + 3).choose 3) +
          ((D + 2).choose 2 + (D + 2).choose 3) := by
        simp only [Nat.add_assoc, Nat.reduceAdd]
        ac_rfl
      _ = _ := rfl

/-- paper: lem:aux -/
theorem twice_L (D : ℕ) : 2 * L D = (D + 1) * I D := by
  unfold L I
  have h₁ := Nat.add_one_mul_choose_eq (D + 2) 3
  have h₂ := Nat.choose_succ_succ (D + 2) 3
  nlinarith only [h₁, h₂]

/-- paper: lem:aux -/
theorem twice_S (D : ℕ) : 2 * S D = (3 * D + 5) * I D := by
  induction D with
  | zero => decide
  | succ D ih =>
    change 2 * (∑ r ∈ range ((D + 1) + 1), r * (r + 1) ^ 2) = _
    rw [sum_range_succ]
    change 2 * (S D + (D + 1) * (D + 1 + 1) ^ 2) = _
    have hi : I (D + 1) = (D + 2).choose 2 + I D := Nat.choose_succ_succ _ _
    rw [hi]
    have hc := congrArg (fun x : ℕ => (3 * D + 8) * x) (twice_choose_two (D + 1))
    have h₃ : 6 * I D = _ := six_choose_three D
    nlinarith only [ih, hc, h₃]

/-- paper: lem:aux -/
theorem S_eq (D : ℕ) : S D = 3 * L D + I D := by
  nlinarith only [twice_S D, twice_L D]

end MmxLean.A
