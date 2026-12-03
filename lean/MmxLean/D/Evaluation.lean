module

public import MmxLean.A.Valuations
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace MmxLean.D

open Finset Matrix

variable {R : Type*} [CommRing R]

/-- paper: lem:rich -/
theorem det_mem_pow_of_columns {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Ideal R) (M : Matrix ι ι R) (d : ι → ℕ) (h : ∀ i j, M i j ∈ I ^ d j) :
    M.det ∈ I ^ ∑ j, d j := by
  rw [det_apply']
  apply Submodule.sum_mem
  intro σ _
  apply Ideal.mul_mem_left
  rw [← prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun j _ => h (σ j) j

/-- paper: lem:global -/
private theorem det_mem_pow_of_expansion {ι μ : Type*} [Fintype ι] [DecidableEq ι]
    (I : Ideal R) (M : Matrix ι ι R) (s : ι → Finset μ) (c : ι → μ → R)
    (b : μ → ι → R) (d : μ → ℕ) (E : ℕ)
    (hM : ∀ i j, M i j = ∑ k ∈ s j, c j k * b k i)
    (hb : ∀ k i, b k i ∈ I ^ d k)
    (hE : ∀ t : ι → μ, Function.Injective t → E ≤ ∑ j, d (t j)) :
    M.det ∈ I ^ E := by
  classical
  let D := (detRowAlternating (R := R) (n := ι)).toMultilinearMap
  have hT : M.transpose = fun j => ∑ k ∈ s j, c j k • b k := by
    ext j i
    simpa only [transpose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hM i j
  rw [← det_transpose M]
  change D M.transpose ∈ I ^ E
  rw [hT, D.map_sum_finset (fun j k => c j k • b k) s]
  apply Submodule.sum_mem
  intro t _
  rw [D.map_smul_univ (fun j => c j (t j)) (fun j => b (t j))]
  apply Submodule.smul_mem
  let B : Matrix ι ι R := of fun j i => b (t j) i
  change B.det ∈ I ^ E
  by_cases ht : Function.Injective t
  · rw [← det_transpose B]
    exact Ideal.pow_le_pow_right (hE t ht)
      (det_mem_pow_of_columns I B.transpose (fun j => d (t j)) (fun i j => hb (t j) i))
  · obtain ⟨j, k, heq, hne⟩ := Function.not_injective_iff.mp ht
    rw [det_zero_of_row_eq hne (show B j = B k from congrArg b heq)]
    exact Ideal.zero_mem _

/-- paper: lem:global -/
private theorem initial_sum_le {n : ℕ} (w : ℕ → ℕ) (hw : Monotone w)
    (f : Fin n → ℕ) (hf : Function.Injective f) :
    ∑ k ∈ range n, w k ≤ ∑ j, w (f j) := by
  let π := Tuple.sort f
  have hπ : StrictMono (f ∘ π) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hf.comp π.injective)
  have hp (k : ℕ) (hk : k < n) : k ≤ (f ∘ π) ⟨k, hk⟩ := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k < n := by omega
      exact (ih hk').trans_lt (hπ (show (⟨k, hk'⟩ : Fin n) < ⟨k + 1, hk⟩ from k.lt_succ_self))
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ ≤ ∑ j, w (f (π j)) := sum_le_sum fun j _ => hw (hp j.val j.isLt)
    _ = _ := Equiv.sum_comp π (fun j => w (f j))

-- A row index supplies the bound for index zero, including in statements allowing an empty matrix.
open Polynomial in
/-- paper: lem:curve -/
theorem D4 {n : ℕ} (I : Ideal R) (f : Fin n → R[X]) (x : Fin n → R)
    (hx : ∀ i, x i - x ⟨0, Nat.zero_lt_of_lt i.isLt⟩ ∈ I) :
    (of fun i k => (f k).eval (x i)).det ∈ I ^ (n * (n - 1) / 2) := by
  classical
  cases n with
  | zero => simp
  | succ n =>
    let g (j : Fin (n + 1)) := taylor (x 0) (f j)
    apply det_mem_pow_of_expansion I _ (fun j => (g j).support) (fun j k => (g j).coeff k)
      (fun k i => (x i - x 0) ^ k) id
    · intro i j
      calc
        _ = (g j).eval (x i - x 0) := by simp [g, taylor_eval]
        _ = _ := eval_eq_sum
    · intro k i
      exact Ideal.pow_mem_pow (hx i) k
    · intro t ht
      simpa [sum_range_id] using initial_sum_le id monotone_id t ht

-- Within total degree q, the first exponent numbers the q + 1 monomials from zero.
private def monomialIndex (m : Fin 2 →₀ ℕ) : ℕ := A.degreeStart (m 0 + m 1) + m 0

/-- paper: lem:rich -/
private theorem degree_monomialIndex (m : Fin 2 →₀ ℕ) :
    A.e (monomialIndex m) = m 0 + m 1 := by
  apply (A.e_eq_iff _ _).mpr
  rw [monomialIndex, A.degreeStart_succ]
  omega

/-- paper: lem:rich -/
private theorem monomialIndex_injective : Function.Injective monomialIndex := by
  intro m m' h
  have hdeg := congrArg A.e h
  simp only [degree_monomialIndex] at hdeg
  unfold monomialIndex at h
  rw [hdeg] at h
  ext i
  fin_cases i
  · change m 0 = m' 0
    omega
  · change m 1 = m' 1
    omega

open MvPolynomial in
/-- paper: lem:global -/
theorem D5 {n : ℕ} (I : Ideal R) (f : Fin n → MvPolynomial (Fin 2) R)
    (p : Fin n → Fin 2 → R) (hp : ∀ i j, p i j - p ⟨0, Nat.zero_lt_of_lt i.isLt⟩ j ∈ I) :
    (of fun i k => eval (p i) (f k)).det ∈ I ^ A.E2 n := by
  classical
  cases n with
  | zero => simp [A.E2]
  | succ n =>
    let y (i : Fin (n + 1)) (a : Fin 2) := p i a - p 0 a
    let g (j : Fin (n + 1)) := aeval (fun a => X a + C (p 0 a)) (f j)
    apply det_mem_pow_of_expansion I _ (fun j => (g j).support) (fun j m => (g j).coeff m)
      (fun m i => y i 0 ^ m 0 * y i 1 ^ m 1) (fun m => m 0 + m 1)
    · intro i j
      calc
        _ = eval (y i) (g j) := by
          change eval (p i) (f j) = aeval (y i) (g j)
          simp [g, comp_aeval_apply, y, aeval_eq_eval]
        _ = _ := by rw [eval_eq']; simp [Fin.prod_univ_two]
    · intro m i
      rw [pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hp i 0) _) (Ideal.pow_mem_pow (hp i 1) _)
    · intro t ht
      simpa only [A.E2, Function.comp_apply, degree_monomialIndex] using
        initial_sum_le A.e A.e_monotone (monomialIndex ∘ t) (monomialIndex_injective.comp ht)

end MmxLean.D
