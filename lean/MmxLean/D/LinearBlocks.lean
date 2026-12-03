module

public import MmxLean.A.Blocks
public import MmxLean.D.Evaluation
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

namespace MmxLean.D

open Finset Matrix

variable {R : Type*} [CommRing R]

private def shiftCoeff (a : R) (n k : ℕ) : R := a ^ (n - k) * n.choose k

/-- paper: lem:rich -/
private theorem shifted_power {r : ℕ} (z a : R) (n : Fin (r + 1)) :
    z ^ (n : ℕ) = ∑ k : Fin (r + 1), (z - a) ^ (k : ℕ) * shiftCoeff a n k := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (z - a) ^ k * shiftCoeff a n k)]
  calc
    _ = ((z - a) + a) ^ (n : ℕ) := by rw [sub_add_cancel]
    _ = ∑ k ∈ range (n.val + 1), (z - a) ^ k * shiftCoeff a n k := by
      simp only [add_pow, shiftCoeff, mul_assoc]
    _ = _ := by
      apply sum_subset (range_mono (show n.val + 1 ≤ r + 1 from n.isLt))
      intro k _ hk
      have hnk : n.val < k := by simp only [mem_range] at hk; omega
      simp [shiftCoeff, Nat.choose_eq_zero_of_lt hnk]

-- Rows number the points by the same product type that indexes the exponent pairs in the columns.
/-- paper: lem:rich -/
theorem D6 (r : ℕ) (I : Ideal R) (U V : Fin (r + 1) × Fin (r + 1) → R)
    (hU : ∀ i, U i - U 0 ∈ I) (hV : ∀ i, V i - V 0 ∈ I) :
    (of fun i (j : Fin (r + 1) × Fin (r + 1)) =>
      U i ^ (j.1 : ℕ) * V i ^ (j.2 : ℕ)).det ∈ I ^ (r * (r + 1) ^ 2) := by
  classical
  let S := Fin (r + 1) × Fin (r + 1)
  let B : Matrix S S R := of fun i j => (U i - U 0) ^ (j.1 : ℕ) * (V i - V 0) ^ (j.2 : ℕ)
  let C : Matrix S S R := of fun j k => shiftCoeff (U 0) k.1 j.1 * shiftCoeff (V 0) k.2 j.2
  have hM : (of fun i (j : S) => U i ^ (j.1 : ℕ) * V i ^ (j.2 : ℕ)) = B * C := by
    ext i j
    rw [of_apply, shifted_power (U i) (U 0) j.1, shifted_power (V i) (V 0) j.2,
      Matrix.mul_apply (M := B) (N := C)]
    rw [Fintype.sum_prod_type, sum_mul]
    simp only [mul_sum, B, C, of_apply]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    ring
  have hdeg : (∑ j : S, (j.1.val + j.2.val)) = r * (r + 1) ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_eq_sum_range]
    rw [Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ range (r + 1), (a + b))]
    exact A.linear_blocks r
  rw [hM, det_mul]
  apply Ideal.mul_mem_right
  rw [← hdeg]
  apply det_mem_pow_of_columns
  intro i j
  rw [pow_add]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hU i) _) (Ideal.pow_mem_pow (hV i) _)

end MmxLean.D
