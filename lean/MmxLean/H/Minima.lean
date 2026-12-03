module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.Interval.Set.Fin
import Mathlib.Data.Set.Finite.Lemmas

@[expose] public section

namespace MmxLean.H

open Module Submodule Set Metric

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

-- Index j counts the j + 1 independent vectors required by the minimum.
def successiveMinimum (j : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ v : Fin (j + 1) → E, LinearIndependent ℝ v ∧
    ∀ i, v i ∈ L ∧ ‖v i‖ ≤ r}

def IsMinimaFlag {n : ℕ} (v : Fin n → E) : Prop :=
  LinearIndependent ℝ v ∧ (∀ i, v i ∈ L) ∧
    ∀ i x, x ∈ L → x ∉ span ℝ (v '' Iio i) → ‖v i‖ ≤ ‖x‖

/-- paper: lem:minima -/
private theorem shortest_outside (P : Submodule ℝ E) (hP : P ≠ ⊤) :
    ∃ y ∈ L, y ∉ P ∧ ∀ x ∈ L, x ∉ P → ‖y‖ ≤ ‖x‖ := by
  obtain ⟨x, hxL, hxP⟩ : ∃ x ∈ L, x ∉ P := by
    by_contra! h
    exact hP (top_unique ((IsZLattice.span_top (K := ℝ) (L := L)) ▸ span_le.mpr h))
  let S := (closedBall (0 : E) ‖x‖ ∩ (L : Set E)) \ (P : Set E)
  have hfinite : (closedBall (0 : E) ‖x‖ ∩ (L : Set E)).Finite := by
    change (closedBall (0 : E) ‖x‖ ∩ (L.toAddSubgroup : Set E)).Finite
    have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall AddSubgroup.isClosed_of_discreteTopology
  have hx : x ∈ S := ⟨⟨mem_closedBall_zero_iff.mpr le_rfl, hxL⟩, hxP⟩
  obtain ⟨y, hy, hmin⟩ := Set.exists_min_image S norm (hfinite.subset sdiff_subset) ⟨x, hx⟩
  refine ⟨y, hy.1.2, hy.2, fun z hzL hzP ↦ ?_⟩
  rcases le_total ‖z‖ ‖x‖ with h | h
  · exact hmin z ⟨⟨mem_closedBall_zero_iff.mpr h, hzL⟩, hzP⟩
  · exact (hmin x hx).trans h

/-- paper: lem:minima -/
theorem exists_minimaFlag (n : ℕ) (hn : n ≤ finrank ℝ E) :
    ∃ v : Fin n → E, IsMinimaFlag L v := by
  induction n with
  | zero => exact ⟨Fin.elim0, linearIndependent_empty_type, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨v, hli, hL, hmin⟩ := ih (by omega)
    have hdim : finrank ℝ (span ℝ (range v)) < finrank ℝ E := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
      omega
    obtain ⟨y, hyL, hyP, hshort⟩ :=
      shortest_outside L (span ℝ (range v)) (lt_top_of_finrank_lt_finrank hdim).ne
    let w : Fin (m + 1) → E := Fin.snoc v y
    refine ⟨w, hli.finSnoc hyP, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa [w] using hyL
      · simpa [w] using hL i
    · intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · have hI : Iio (Fin.last m) = range (Fin.castSucc : Fin m → Fin (m+1)) := by
          rw [Fin.range_castSucc]
          rfl
        simpa only [w, hI, ← Set.range_comp, Fin.snoc_comp_castSucc, Fin.snoc_last] using hshort
      · simpa [w, ← Fin.image_castSucc_Iio, ← Set.image_comp, Fin.snoc_comp_castSucc] using hmin i

omit [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] in
/-- paper: lem:minima -/
theorem flag_monotone {n : ℕ} {v : Fin n → E} (hv : IsMinimaFlag L v) :
    Monotone (fun i ↦ ‖v i‖) :=
  fun _ j hij ↦ hv.2.2 _ _ (hv.2.1 j) (hv.1.notMem_span_image (not_lt.mpr hij))

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- paper: lem:minima -/
theorem successiveMinimum_eq {n : ℕ} {v : Fin n → E} (hv : IsMinimaFlag L v) (j : Fin n) :
    successiveMinimum L j = ‖v j‖ := by
  unfold successiveMinimum
  apply IsLeast.csInf_eq
  constructor
  · let f : Fin (j.val + 1) → Fin n := Fin.castLE j.isLt
    refine ⟨v ∘ f, hv.1.comp f (Fin.castLE_injective _), fun i ↦ ?_⟩
    exact ⟨hv.2.1 _, flag_monotone L hv (show f i ≤ j from Nat.le_of_lt_succ i.isLt)⟩
  · rintro r ⟨w, hw, hwL⟩
    by_contra! hlt
    have hle : span ℝ (range w) ≤ span ℝ (v '' Iio j) := by
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      by_contra hnot
      exact (hv.2.2 j _ (hwL i).1 hnot).not_gt ((hwL i).2.trans_lt hlt)
    let g (i : Fin j.val) : Fin n := ⟨i, i.isLt.trans j.isLt⟩
    have hI : v '' Iio j = range (v ∘ g) := by
      ext x
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i.val, hi⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨g i, i.isLt, rfl⟩
    rw [hI] at hle
    have hcard := (Submodule.finrank_mono hle).trans (finrank_range_le_card (R := ℝ) (v ∘ g))
    simp [finrank_span_eq_card hw] at hcard

end

end MmxLean.H
