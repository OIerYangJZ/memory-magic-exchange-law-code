module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Algebra.Module.Lattice.Basic

@[expose] public section

namespace MmxLean.D

open Matrix

/-- paper: lem:aux -/
theorem D3 {F : Type*} [Field F] {N h : ℕ} (M : Matrix (Fin N) (Fin h) F)
    (hr : M.rank < h) : ∃ v : Fin h → F, v ≠ 0 ∧ M.mulVec v = 0 := by
  have hk : M.mulVecLin.ker ≠ ⊥ := by
    intro hk
    have he := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hk)
    rw [M.finrank_range_mulVecLin, Module.finrank_fin_fun] at he
    exact hr.ne he
  obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  exact ⟨v, hn, hv⟩

/-- paper: lem:aux -/
private theorem independent_columns {F : Type*} [Field F] {N h k : ℕ}
    (M : Matrix (Fin N) (Fin h) F) (hk : M.rank = k) :
    ∃ cols : Fin k ↪ Fin h, LinearIndependent F (fun i => M.col (cols i)) := by
  classical
  have hs := Submodule.exists_fun_fin_finrank_span_eq F (Set.range M.col)
  rw [M.finrank_span_range_col, hk] at hs
  obtain ⟨g, hg, _, hind⟩ := hs
  choose c hc using hg
  have hcomp : (fun i => M.col (c i)) = g := funext hc
  have hinj : Function.Injective c := by
    intro i j hij
    apply hind.injective
    rw [← hc i, ← hc j, hij]
  refine ⟨⟨c, hinj⟩, ?_⟩
  change LinearIndependent F (fun i => M.col (c i))
  rwa [hcomp]

/-- paper: lem:aux -/
private theorem exists_nonzero_minor {F : Type*} [Field F] {N h k : ℕ}
    (M : Matrix (Fin N) (Fin h) F) (hk : M.rank = k) :
    ∃ (rows : Fin k ↪ Fin N) (cols : Fin k ↪ Fin h), (M.submatrix rows cols).det ≠ 0 := by
  obtain ⟨cols, hc⟩ := independent_columns M hk
  let B := (M.submatrix id cols).transpose
  have hrow : LinearIndependent F B.row := hc
  obtain ⟨rows, hr⟩ := independent_columns B (show B.rank = k by simpa using hrow.rank_matrix)
  exact ⟨rows, cols, nonsingular_iff_det_ne_zero.mp (.of_linearIndependent_row hr)⟩

open Submodule in
/-- paper: lem:aux -/
private theorem rank_fraction_field {R F : Type*} [CommRing R] [IsDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] {N h : ℕ} (M : Matrix (Fin N) (Fin h) R) :
    (M.map (algebraMap R F)).rank = M.rank := by
  let g := (Algebra.linearMap R F).compLeft (Fin N)
  have hg : Function.Injective g := fun _ _ he => funext fun i =>
    IsFractionRing.injective R F (congrFun he i)
  let s := Set.range ((M.map (algebraMap R F)).col)
  have hs : (span R (Set.range M.col)).map g = span R s := by
    rw [map_span, ← Set.range_comp]
    rfl
  calc
    _ = Set.finrank R s := Set.finrank_eq_of_isLattice F s
      (IsLattice.of_fg F (fg_span (Set.finite_range _)))
    _ = _ := by
      change Module.finrank R (span R s) = Module.finrank R (span R (Set.range M.col))
      rw [← hs]
      exact (equivMapOfInjective g hg _).finrank_eq.symm

/-- paper: lem:aux -/
theorem D3_signed_minors {R : Type*} [CommRing R] [IsDomain R] {N h : ℕ}
    (M : Matrix (Fin N) (Fin h) R) (hr : M.rank < h) :
    ∃ v : Fin h → R, v ≠ 0 ∧ M.mulVec v = 0 ∧ ∀ j, v j = 0 ∨
      ∃ (rows : Fin M.rank ↪ Fin N) (cols : Fin M.rank ↪ Fin h),
        v j = (M.submatrix rows cols).det ∨ v j = -(M.submatrix rows cols).det := by
  classical
  let φ := algebraMap R (FractionRing R)
  let A := M.map φ
  let k := M.rank
  have hA : A.rank = k := rank_fraction_field M
  obtain ⟨rows, cols, hminor⟩ := exists_nonzero_minor A hA
  have hminorR : (M.submatrix rows cols).det ≠ 0 := by
    intro hz
    apply hminor
    change ((M.map φ).submatrix rows cols).det = 0
    rw [← φ.map_det_submatrix, hz, map_zero]
  have hex : ∃ a : Fin h, a ∉ Set.range cols := by
    by_contra! hall
    have hc := Fintype.card_le_of_surjective cols hall
    simp only [Fintype.card_fin] at hc
    exact hr.not_ge hc
  obtain ⟨a, ha⟩ := hex
  let C : Fin (k + 1) ↪ Fin h :=
    ⟨Fin.cons a (cols : Fin k → Fin h), Fin.cons_injective_of_injective ha cols.injective⟩
  let minorCols (j : Fin (k + 1)) := j.succAboveEmb.trans C
  let w (j : Fin (k + 1)) : R := (-1 : R) ^ (j : ℕ) * (M.submatrix rows (minorCols j)).det
  let v := Function.extend (C : Fin (k + 1) → Fin h) w 0
  have hv (j : Fin (k + 1)) : v (C j) = w j := C.injective.extend_apply w 0 j
  refine ⟨v, ?_, ?_, ?_⟩
  · intro hz
    have hc : minorCols 0 = cols := by
      apply Function.Embedding.ext
      intro j
      change Fin.cons (α := fun _ => Fin h) a cols ((0 : Fin (k + 1)).succAbove j) = cols j
      simp
    have hzero := congrFun hz (C 0)
    rw [hv] at hzero
    exact hminorR (by simpa [w, hc] using hzero)
  · dsimp only [v]
    rw [mulVec_extend_zero C.injective]
    funext i
    let rr : Fin (k + 1) → Fin N := Fin.cons i rows
    let T := M.submatrix rr C
    have hzF : (A.submatrix rr C).det = 0 := by
      by_contra hn
      have hle := rank_submatrix_le A rr C
      rw [rank_of_det_ne_zero hn, Fintype.card_fin, hA] at hle
      exact (Nat.not_succ_le_self k) hle
    have hz : T.det = 0 := by
      apply IsFractionRing.injective R (FractionRing R)
      rw [map_zero]
      exact (φ.map_det_submatrix M rr C).trans hzF
    rw [det_succ_row_zero T] at hz
    change (∑ j, M i (C j) * w j) = 0
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hz
    have hdelete : T.submatrix Fin.succ j.succAbove = M.submatrix rows (minorCols j) := by
      ext u z
      exact congrArg (fun b => M b (C (j.succAbove z))) (Fin.cons_succ _ _ u)
    have hfirst : T 0 j = M i (C j) := congrArg (fun b => M b (C j)) (Fin.cons_zero _ _)
    rw [hdelete, hfirst]
    dsimp only [w]
    ring
  · intro j
    by_cases hj : j ∈ Set.range C
    · obtain ⟨t, rfl⟩ := hj
      refine Or.inr ⟨rows, minorCols t, ?_⟩
      rw [hv]
      rcases neg_one_pow_eq_or R (t : ℕ) with hs | hs <;> simp [w, hs]
    · exact Or.inl (Function.extend_apply' (f := (C : Fin (k + 1) → Fin h)) w (0 : Fin h → R) j hj)

end MmxLean.D
