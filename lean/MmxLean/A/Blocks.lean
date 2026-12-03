module

public import MmxLean.A.Counts
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace MmxLean.A

open Finset

/-- paper: lem:rich -/
theorem h_interval_counterexample :
    ¬ (h 1 - h (1 - 2) = ∑ a ∈ Icc (1 + 1 - 2) 1, (a + 1) ^ 2) := by decide

-- A cut before degree zero contributes the empty prefix, of size zero.
/-- paper: lem:rich -/
theorem h_interval (r j : ℕ) (_hj : 1 ≤ j) (_hr : j ≤ r + 1) :
    h r - (if j ≤ r then h (r - j) else 0) =
      ∑ a ∈ Icc (r + 1 - j) r, (a + 1) ^ 2 := by
  have hp : (if j ≤ r then h (r - j) else 0) =
      ∑ a ∈ range (r + 1 - j), (a + 1) ^ 2 := by
    split
    · rename_i hjr
      rw [h, show r - j + 1 = r + 1 - j by omega]
    · rw [show r + 1 - j = 0 by omega]
      simp
  have hs := sum_range_add_sum_Ico (fun a : ℕ => (a + 1) ^ 2)
    (show r + 1 - j ≤ r + 1 by omega)
  rw [Ico_add_one_right_eq_Icc] at hs
  rw [hp, h]
  omega

/-- paper: lem:rich -/
theorem interval_weight_le (r j : ℕ) :
    ∑ a ∈ Icc (r + 1 - j) r, a * (a + 1) ^ 2 ≤
      r * ∑ a ∈ Icc (r + 1 - j) r, (a + 1) ^ 2 := by
  rw [mul_sum]
  exact sum_le_sum fun a ha => Nat.mul_le_mul_right _ (mem_Icc.mp ha).2

/-- paper: lem:rich -/
theorem linear_blocks (r : ℕ) :
    ∑ α ∈ range (r + 1), ∑ β ∈ range (r + 1), (α + β) = r * (r + 1) ^ 2 := by
  have hs := sum_range_id_mul_two (r + 1)
  rw [Nat.add_sub_cancel] at hs
  have hrow (a : ℕ) : (∑ b ∈ range (r + 1), (a + b)) =
      (r + 1) * a + ∑ b ∈ range (r + 1), b := by
    rw [sum_add_distrib]
    simp
  simp_rw [hrow]
  rw [sum_add_distrib, ← mul_sum, sum_const]
  simp only [card_range, nsmul_eq_mul, Nat.cast_id]
  nlinarith only [congrArg (fun x : ℕ => (r + 1) * x) hs]

def blockRadius (d : ℕ) (js : List ℕ) (i : ℕ) : ℕ := d - (js.take i).sum

-- The range of i ensures that js[i]! always selects an entry of js.
/-- paper: lem:rich -/
theorem partition_indices (d : ℕ) (js : List ℕ) (_hjs : ∀ j ∈ js, 1 ≤ j)
    (hpre : js.dropLast.sum ≤ d) (htot : d < js.sum) (f : ℕ → ℝ) :
    ∑ i ∈ range js.length,
        ∑ a ∈ Icc (blockRadius d js i + 1 - js[i]!) (blockRadius d js i), f a =
      ∑ a ∈ range (d + 1), f a := by
  let F (i : ℕ) := ∑ a ∈ range (d + 1 - (js.take i).sum), f a
  calc
    _ = ∑ i ∈ range js.length, (F i - F (i + 1)) := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      have ht : js.dropLast.take i = js.take i := by
        rw [List.dropLast_eq_take, List.take_take, Nat.min_eq_left (by omega)]
      have hsum := congrArg List.sum (List.take_append_drop i js.dropLast)
      rw [List.sum_append, ht] at hsum
      have hnext : (js.take (i + 1)).sum = (js.take i).sum + js[i]! := by
        simp only [List.take_succ_eq_append_getElem hi', List.sum_append, List.sum_singleton,
          getElem!_pos js i hi']
      have htop : blockRadius d js i + 1 = d + 1 - (js.take i).sum := by
        unfold blockRadius
        omega
      have hbot : blockRadius d js i + 1 - js[i]! = d + 1 - (js.take (i + 1)).sum := by
        rw [htop, hnext, Nat.sub_sub]
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sub f (Nat.sub_le _ _), hbot, htop]
    _ = F 0 - F js.length := sum_range_sub' F js.length
    _ = _ := by simp [F, Nat.sub_eq_zero_of_le (show d + 1 ≤ js.sum by omega)]

end MmxLean.A
