module

public import Mathlib.NumberTheory.Zsqrtd.ToReal
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Prime.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.RingTheory.Int.Basic

@[expose] public section

namespace MmxLean.D

open Finset Matrix

noncomputable def σp (a : Zsqrtd 2) : ℝ := a.re + a.im * Real.sqrt 2

noncomputable def σm (a : Zsqrtd 2) : ℝ := a.re - a.im * Real.sqrt 2

/-- paper: lem:aux -/
theorem D1 (Δ : Zsqrtd 2) (hΔ : Δ ≠ 0) : 1 ≤ |σp Δ * σm Δ| := by
  have hn : Δ.norm ≠ 0 := by
    have hp : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
    exact mt (Zsqrtd.norm_eq_zero (fun z hz => hp.not_isSquare ⟨z, hz⟩) Δ).mp hΔ
  have hprod : σp Δ * σm Δ = (Δ.norm : ℝ) := by
    rw [σp, σm, Zsqrtd.norm_def]
    push_cast
    linear_combination -(Δ.im : ℝ) ^ 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [hprod, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hn

/-- paper: lem:aux -/
theorem D1_vanishing (Δ : Zsqrtd 2) (h : |σp Δ| * |σm Δ| < 1) : Δ = 0 := by
  rw [← abs_mul] at h
  by_contra hΔ
  exact (D1 Δ hΔ).not_gt h

/-- paper: lem:aux -/
theorem D2 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (h : ∀ i j, |M i j| ≤ c j) : |M.det| ≤ n.factorial * ∏ j, c j := by
  classical
  rw [det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ∏ j, c j := by
      apply sum_le_sum
      intro σ _
      have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
      rw [abs_mul, hs, one_mul, abs_prod]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => h (σ j) j)
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

/-- paper: lem:aux -/
theorem D2_change_of_basis {R : Type*} [CommRing R] {n : ℕ}
    (M C : Matrix (Fin n) (Fin n) R) : (M * C).det = M.det * C.det :=
  det_mul M C

end MmxLean.D
