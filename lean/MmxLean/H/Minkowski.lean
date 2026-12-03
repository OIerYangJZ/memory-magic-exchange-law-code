module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MmxLean.H

open MeasureTheory Module Set Metric

noncomputable section

/-- paper: lem:minima -/
theorem minkowski_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set E}
    (hsym : ∀ x ∈ S, -x ∈ S) (hconv : Convex ℝ S)
    (hvol : ZLattice.covolume L μ * 2 ^ finrank ℝ E < μ.real S) :
    ∃ x ∈ L, x ≠ 0 ∧ x ∈ S := by
  let b := Free.chooseBasis ℤ L
  let F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hf : IsAddFundamentalDomain L F μ := ZLattice.isAddFundamentalDomain b μ
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ hf] at hvol
  have hF : μ F ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded (b.ofZLatticeBasis ℝ)).measure_lt_top.ne
  have h : μ F * 2 ^ finrank ℝ E < μ S := by
    by_contra! h
    have hh := ENNReal.toReal_mono (show μ F * 2 ^ finrank ℝ E ≠ ⊤ by finiteness) h
    exact hvol.not_ge (by simpa [measureReal_def, ENNReal.toReal_mul] using hh)
  have hf' : IsAddFundamentalDomain L.toAddSubgroup F μ := hf
  have : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  obtain ⟨x, hx, hS⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hf' hsym hconv h
  exact ⟨x, x.property, fun h0 ↦ hx (Subtype.ext h0), hS⟩

abbrev SectionSpace := (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)

/-- paper: lem:projected-sections -/
theorem section_box_point (L : Submodule ℤ SectionSpace) [DiscreteTopology L] [IsZLattice ℝ L]
    {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (h : 4 * ZLattice.covolume L < Real.pi * a * b * r ^ 2) :
    ∃ z ∈ L, z ≠ 0 ∧ |z.1.1| ≤ a ∧ |z.1.2| ≤ b ∧ ‖z.2‖ ≤ r := by
  let S : Set SectionSpace :=
    (Icc (-a) a ×ˢ Icc (-b) b) ×ˢ closedBall 0 r
  have hsym : ∀ z ∈ S, -z ∈ S := by
    rintro ⟨⟨x, y⟩, w⟩ ⟨⟨hx, hy⟩, hw⟩
    exact ⟨⟨⟨by dsimp; linarith only [hx.2], by dsimp; linarith only [hx.1]⟩,
      ⟨by dsimp; linarith only [hy.2], by dsimp; linarith only [hy.1]⟩⟩,
      mem_closedBall_zero_iff.mpr (by simpa using mem_closedBall_zero_iff.mp hw)⟩
  have hconv : Convex ℝ S :=
    ((convex_Icc _ _).prod (convex_Icc _ _)).prod (convex_closedBall _ _)
  have hvolume : volume.real S = (2 * a) * (2 * b) * (r ^ 2 * Real.pi) := by
    simp only [S, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_pow, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (show 0 ≤ a - -a by linarith),
      ENNReal.toReal_ofReal (show 0 ≤ b - -b by linarith),
      ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal Real.pi_pos.le]
    ring
  have hdim : finrank ℝ SectionSpace = 4 := by simp [Module.finrank_prod]
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have : (volume : Measure SectionSpace).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨z, hz, hne, ⟨⟨hx, hy⟩, hw⟩⟩ := minkowski_point L volume hsym hconv (by
    rw [hvolume, hdim]
    linarith only [h])
  exact ⟨z, hz, hne, abs_le.mpr hx, abs_le.mpr hy, mem_closedBall_zero_iff.mp hw⟩

end

end MmxLean.H
