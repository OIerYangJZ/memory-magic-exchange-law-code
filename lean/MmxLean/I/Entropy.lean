module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MmxLean.I

open Finset
open scoped NNReal

noncomputable section

structure Law (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ≥0
  total : ∑ x, weight x = 1

namespace Law

variable {Ω A W : Type*} [Fintype Ω] [Fintype A] [Fintype W]

def mass (p : Law Ω) (x : Ω) : ℝ := p.weight x

/-- paper: Gibbs variational inequality -/
theorem mass_nonneg (p : Law Ω) (x : Ω) : 0 ≤ p.mass x := (p.weight x).coe_nonneg

/-- paper: Gibbs variational inequality -/
theorem sum_mass (p : Law Ω) : ∑ x, p.mass x = 1 := by
  simp only [mass, ← NNReal.coe_sum, p.total, NNReal.coe_one]

def support (p : Law Ω) : Finset Ω := univ.filter fun x => 0 < p.mass x

def expect (p : Law Ω) (f : Ω → ℝ) : ℝ := ∑ x, p.mass x * f x

/-- paper: Gibbs variational inequality -/
theorem expect_sub_mul (p : Law Ω) (f g : Ω → ℝ) (s : ℝ) :
    p.expect (fun x => f x - s * g x) = p.expect f - s * p.expect g := by
  simp only [expect, mul_sub, sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

def first (p : Law (A × W)) : Law A where
  weight a := ∑ w, p.weight (a, w)
  total := (Fintype.sum_prod_type p.weight).symm.trans p.total

def second (p : Law (A × W)) : Law W where
  weight w := ∑ a, p.weight (a, w)
  total := (Fintype.sum_prod_type_right p.weight).symm.trans p.total

/-- paper: lem:gibbs -/
theorem first_mass (p : Law (A × W)) (a : A) : p.first.mass a = ∑ w, p.mass (a, w) := by
  simp only [first, mass, NNReal.coe_sum]

/-- paper: lem:gibbs -/
theorem second_mass (p : Law (A × W)) (w : W) : p.second.mass w = ∑ a, p.mass (a, w) := by
  simp only [second, mass, NNReal.coe_sum]

/-- paper: lem:gibbs -/
theorem mass_le_first (p : Law (A × W)) (z : A × W) : p.mass z ≤ p.first.mass z.1 := by
  rw [first_mass]
  exact single_le_sum (fun w _ => p.mass_nonneg (z.1, w)) (mem_univ z.2)

/-- paper: lem:gibbs -/
theorem mass_le_second (p : Law (A × W)) (z : A × W) : p.mass z ≤ p.second.mass z.2 := by
  rw [second_mass]
  exact single_le_sum (fun a _ => p.mass_nonneg (a, z.2)) (mem_univ z.1)

/-- paper: lem:gibbs -/
theorem expect_first (p : Law (A × W)) (f : A → ℝ) :
    p.expect (fun z => f z.1) = p.first.expect f := by
  simp only [expect, Fintype.sum_prod_type, first_mass, Finset.sum_mul]

/-- paper: lem:gibbs -/
theorem expect_second (p : Law (A × W)) (f : W → ℝ) :
    p.expect (fun z => f z.2) = p.second.expect f := by
  simp only [expect, Fintype.sum_prod_type_right, second_mass, Finset.sum_mul]

/-- paper: Gibbs variational inequality -/
theorem expect_le_logb (p : Law Ω) (f : Ω → ℝ) {c : ℝ}
    (hc : p.expect (fun x => (2 : ℝ) ^ f x) ≤ c) : p.expect f ≤ Real.logb 2 c := by
  have hj : (2 : ℝ) ^ p.expect f ≤ p.expect (fun x => (2 : ℝ) ^ f x) := by
    simpa only [expect, smul_eq_mul] using
      (convexOn_rpow_left (by norm_num : (0 : ℝ) < 2)).map_sum_le
        (fun x _ => p.mass_nonneg x) p.sum_mass (fun x _ => Set.mem_univ (f x))
  have h := hj.trans hc
  exact (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2)
    ((Real.rpow_pos_of_pos (by norm_num) _).trans_le h)).2 h

end Law

variable {Ω A W : Type*} [Fintype Ω] [Fintype A] [Fintype W]

def H (p : Law Ω) : ℝ := p.expect fun x => -Real.logb 2 (p.mass x)

def condH (p : Law (A × W)) : ℝ :=
  p.expect fun z => Real.logb 2 (p.second.mass z.2) - Real.logb 2 (p.mass z)

set_option linter.dupNamespace false in
def I (p : Law (A × W)) : ℝ := H p.first - condH p

def informationDensity (p : Law (A × W)) (z : A × W) : ℝ :=
  Real.logb 2 (p.mass z) - Real.logb 2 (p.first.mass z.1) - Real.logb 2 (p.second.mass z.2)

/-- paper: lem:gibbs -/
theorem information_eq_expect (p : Law (A × W)) : I p = p.expect (informationDensity p) := by
  rw [I, H, ← p.expect_first]
  simp only [condH, informationDensity, Law.expect, mul_neg, mul_sub, sum_neg_distrib,
    sum_sub_distrib]
  abel

/-- paper: Gibbs variational inequality -/
theorem I1_gibbs (p : Law W) (t : W → ℝ≥0) (s : ℝ) :
    H p ≤ s * p.expect (fun w => (t w : ℝ)) +
      Real.logb 2 (∑ w, (2 : ℝ) ^ (-s * (t w : ℝ))) := by
  let f (w : W) := -Real.logb 2 (p.mass w) - s * (t w : ℝ)
  have hb : p.expect (fun w => (2 : ℝ) ^ f w) ≤ ∑ w, (2 : ℝ) ^ (-s * (t w : ℝ)) := by
    apply sum_le_sum
    intro w _
    rcases (p.mass_nonneg w).eq_or_lt with hz | hp
    · simp [← hz, Real.rpow_nonneg]
    · change p.mass w * (2 : ℝ) ^ f w ≤ _
      rw [show f w = -s * (t w : ℝ) - Real.logb 2 (p.mass w) by dsimp [f]; ring,
        Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hp]
      simp [field]
  have h := p.expect_le_logb f hb
  have he : p.expect f = H p - s * p.expect (fun w => (t w : ℝ)) := by
    exact p.expect_sub_mul _ _ _
  linarith only [h, he]

end

end MmxLean.I
