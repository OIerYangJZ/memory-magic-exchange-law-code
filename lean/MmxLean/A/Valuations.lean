module

public import MmxLean.A.Counts
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace MmxLean.A

open Finset

-- The first index of total degree q is the number of monomials of degree strictly below q.
def degreeStart (q : ℕ) : ℕ := (q + 1).choose 2

/-- paper: lem:rich -/
theorem degreeStart_succ (q : ℕ) : degreeStart (q + 1) = degreeStart q + (q + 1) := by
  unfold degreeStart
  rw [Nat.choose_succ_succ' (q + 1) 1, Nat.choose_one_right, add_comm]

/-- paper: lem:rich -/
theorem exists_degree_block (k : ℕ) : ∃ q : ℕ, k < degreeStart (q + 1) := by
  refine ⟨k, ?_⟩
  rw [degreeStart_succ]
  omega

def e (k : ℕ) : ℕ := Nat.find (exists_degree_block k)

def E2 (n : ℕ) : ℕ := ∑ k ∈ range n, e k

/-- paper: lem:rich -/
private theorem e_le_iff (k q : ℕ) : e k ≤ q ↔ k < degreeStart (q + 1) := by
  constructor
  · intro hq
    have hk : k < degreeStart (e k + 1) := Nat.find_spec (exists_degree_block k)
    exact hk.trans_le (Nat.choose_le_choose 2 (Nat.succ_le_succ (Nat.succ_le_succ hq)))
  · exact Nat.find_min' (exists_degree_block k)

/-- paper: lem:rich -/
private theorem le_e_iff (k q : ℕ) : q ≤ e k ↔ degreeStart q ≤ k := by
  cases q with
  | zero => simp [degreeStart]
  | succ q =>
    have hq := e_le_iff k q
    omega

/-- paper: lem:rich -/
theorem e_eq_iff (k q : ℕ) : e k = q ↔ degreeStart q ≤ k ∧ k < degreeStart (q + 1) := by
  rw [← le_e_iff, ← e_le_iff]
  omega

/-- paper: lem:rich -/
theorem e_monotone : Monotone e := by
  intro i j hij
  exact (e_le_iff i (e j)).mpr (hij.trans_lt ((e_le_iff j (e j)).mp le_rfl))

/-- paper: lem:rich -/
theorem e_multiplicity (q : ℕ) :
    ((range (degreeStart (q + 1))).filter fun k => e k = q).card = q + 1 := by
  have hf : ((range (degreeStart (q + 1))).filter fun k => e k = q) =
      Ico (degreeStart q) (degreeStart (q + 1)) := by
    ext k
    simp only [mem_filter, mem_range, mem_Ico, e_eq_iff]
    tauto
  rw [hf, Nat.card_Ico, degreeStart_succ]
  omega

/-- paper: lem:rich -/
private theorem valuation_line (t n : ℕ) : t * n ≤ E2 n + (t + 2).choose 3 := by
  induction t generalizing n with
  | zero => simp
  | succ t prior =>
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases hn : n < degreeStart (t + 1)
      · have hp := prior (n + 1)
        have hc : (t + 1 + 2).choose 3 = degreeStart (t + 1) + (t + 2).choose 3 := rfl
        rw [hc, Nat.succ_mul]
        omega
      · have he := (le_e_iff n (t + 1)).mpr (Nat.le_of_not_gt hn)
        have hs : E2 (n + 1) = E2 n + e n := sum_range_succ e n
        rw [hs, Nat.mul_succ]
        omega

/-- paper: lem:rich -/
theorem valuation_lower (r n : ℕ) :
    (2 * (r : ℤ) * n) - ((2 * r + 2).choose 3 : ℤ) ≤ E2 n := by
  apply sub_le_iff_le_add.mpr
  exact_mod_cast valuation_line (2 * r) n

/-- paper: lem:rich -/
theorem valuation_rich (r n : ℕ) (hn : r ^ 2 + (r + 1) ^ 2 ≤ n) :
    (r : ℤ) * n ≤ 2 * r * n - ((2 * r + 2).choose 3 : ℤ) := by
  have hc : (2 * r + 2).choose 3 ≤ r * (r ^ 2 + (r + 1) ^ 2) := by
    nlinarith only [six_choose_three (2 * r), Nat.zero_le (r ^ 3), Nat.zero_le r]
  have hnat := hc.trans (Nat.mul_le_mul_left r hn)
  have hz : ((2 * r + 2).choose 3 : ℤ) ≤ (r : ℤ) * n := by exact_mod_cast hnat
  linarith only [hz]

/-- paper: lem:rich -/
theorem valuation_sqrt_lower (n : ℕ) :
    (2 * Real.sqrt 2 / 3) * (n : ℝ) ^ (3 / 2 : ℝ) - 2 * n ≤ E2 n := by
  let q := e n
  obtain ⟨hq, hq'⟩ := (e_eq_iff n q).mp rfl
  have hc : 3 * (q + 2).choose 3 = (q + 2) * degreeStart q := by
    unfold degreeStart
    rw [mul_comm]
    exact (Nat.add_one_mul_choose_eq (q + 1) 2).symm
  have hn : 2 * q * n ≤ 3 * E2 n + 2 * n := by
    nlinarith only [valuation_line q n, hc, Nat.mul_le_mul_left (q + 2) hq]
  have hsq : 2 * n ≤ (q + 2) ^ 2 := by
    have ht : 2 * degreeStart (q + 1) = (q + 1) * (q + 2) := twice_choose_two (q + 1)
    nlinarith only [ht, hq', Nat.zero_le q]
  have hroot : Real.sqrt 2 * Real.sqrt n ≤ (q : ℝ) + 2 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hsq⟩
  have hcast : 2 * (q : ℝ) * n ≤ 3 * (E2 n : ℝ) + 2 * n := by exact_mod_cast hn
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.rpow_add_one' (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
  nlinarith only [hcast, mul_le_mul_of_nonneg_right hroot (Nat.cast_nonneg n)]

/-- paper: lem:rich -/
theorem sqrt_coefficient (s : ℝ) (hs : 2 ≤ s) :
    4 / 3 ≤ (2 * Real.sqrt 2 / 3) * Real.sqrt s := by
  have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg 2)
  nlinarith only [h, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end MmxLean.A
