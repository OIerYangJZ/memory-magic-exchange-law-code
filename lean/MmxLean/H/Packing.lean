module

public import MmxLean.H.Minima
public import MmxLean.H.Minkowski
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

@[expose] public section

namespace MmxLean.H

open Module Submodule Set InnerProductSpace MeasureTheory

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- paper: lem:minima -/
private theorem flag_box_zero {n : ℕ} (hdim : finrank ℝ E = Fintype.card (Fin n))
    (L : Submodule ℤ E) {v : Fin n → E} (hv : IsMinimaFlag L v)
    (x : E) (hx : x ∈ L)
    (hbox : ∀ i, |(gramSchmidtOrthonormalBasis hdim v).repr x i| ≤ ‖v i‖ / (n + 1 : ℝ)) :
    x = 0 := by
  classical
  by_contra hne
  let b := gramSchmidtOrthonormalBasis hdim v
  let s := (b.toBasis.repr x).support
  have hs : s.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (by simpa only [ne_eq, map_eq_zero_iff _ b.toBasis.repr.injective] using hne)
  let j := s.max' hs
  have hj : b.repr x j ≠ 0 := by
    rw [← b.coe_toBasis_repr_apply]
    exact Finsupp.mem_support_iff.mp (Finset.max'_mem s hs)
  have hker : span ℝ (v '' Iio j) ≤ LinearMap.ker (b.toBasis.coord j) := by
    apply span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change b.toBasis.repr (v i) j = 0
    rw [b.coe_toBasis_repr_apply]
    exact gramSchmidtOrthonormalBasis_inv_triangular' hdim v hi
  have hmin : ‖v j‖ ≤ ‖x‖ := hv.2.2 j x hx (fun h ↦ hj (by
    have hc := hker h
    simpa only [LinearMap.mem_ker, Basis.coord_apply, b.coe_toBasis_repr_apply] using hc))
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have hcoords (i : Fin n) : |b.repr x i| ≤ ‖v j‖ / (n + 1 : ℝ) := by
    by_cases hi : i ∈ s
    · exact (hbox i).trans (div_le_div_of_nonneg_right
        (flag_monotone L hv (Finset.le_max' s i hi)) hden.le)
    · have hz : b.repr x i = 0 := by
        rw [← b.coe_toBasis_repr_apply]
        exact Finsupp.notMem_support_iff.mp hi
      rw [hz, abs_zero]
      positivity
  let term (k : ℕ) : E := if hk : k < n then b.repr x ⟨k, hk⟩ • b ⟨k, hk⟩ else 0
  have hexp : ∑ k ∈ Finset.range n, term k = x :=
    (Finset.sum_fin_eq_sum_range (fun i : Fin n ↦ b.repr x i • b i)).symm.trans (b.sum_repr x)
  have hnorm : ‖x‖ ≤ (n : ℝ) * (‖v j‖ / (n + 1 : ℝ)) := calc
    _ = ‖∑ k ∈ Finset.range n, term k‖ := congrArg norm hexp.symm
    _ ≤ ∑ _k ∈ Finset.range n, ‖v j‖ / (n + 1 : ℝ) := by
      apply norm_sum_le_of_le
      intro k hk
      have hk' := Finset.mem_range.mp hk
      simpa only [term, dite_eq_left hk', norm_smul, Real.norm_eq_abs,
        b.orthonormal.norm_eq_one, mul_one] using hcoords ⟨k, hk'⟩
    _ = _ := by simp
  have hjpos : 0 < ‖v j‖ := norm_pos_iff.mpr (hv.1.ne_zero j)
  have hh := hmin.trans hnorm
  rw [← mul_div_assoc, le_div_iff₀ hden] at hh
  linarith

/-- paper: lem:packet-coords, lem:minima -/
theorem H5 [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    Monotone (fun i : Fin (finrank ℝ E) ↦ successiveMinimum L i) ∧
    (∏ i : Fin (finrank ℝ E), successiveMinimum L i) ≤
      ((finrank ℝ E : ℝ) + 1) ^ finrank ℝ E * ZLattice.covolume L := by
  classical
  let n := finrank ℝ E
  obtain ⟨v, hv⟩ := exists_minimaFlag L n le_rfl
  have heq (i : Fin n) := successiveMinimum_eq L hv i
  simp_rw [heq]
  refine ⟨flag_monotone L hv, ?_⟩
  have hdim : finrank ℝ E = Fintype.card (Fin n) := (Fintype.card_fin n).symm
  let b := gramSchmidtOrthonormalBasis hdim v
  let f := b.repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
  let w (i : Fin n) := ‖v i‖ / ((n : ℝ) + 1)
  let S := f ⁻¹' Icc (-w) w
  have hw (i : Fin n) : 0 ≤ w i := by dsimp [w]; positivity
  have hsym : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    change -w ≤ f (-x) ∧ f (-x) ≤ w
    rw [map_neg]
    exact ⟨neg_le_neg hx.2, neg_le.mpr hx.1⟩
  have hconv : Convex ℝ S := (convex_Icc _ _).linear_preimage f.toLinearMap
  have hvol : volume.real S ≤ ZLattice.covolume L * 2 ^ n := by
    by_contra! h
    obtain ⟨x, hxL, hne, hx⟩ := minkowski_point L volume hsym hconv h
    exact hne (flag_box_zero hdim L hv x hxL (fun i ↦ abs_le.mpr ⟨hx.1 i, hx.2 i⟩))
  have hmeasure : MeasurePreserving f volume volume :=
    (PiLp.volume_preserving_ofLp (Fin n)).comp b.measurePreserving_repr
  have hvol_eq : volume.real S = (2 : ℝ)^n * (∏ i, ‖v i‖) / ((n : ℝ) + 1)^n := calc
    _ = (volume (Icc (-w) w)).toReal :=
      congrArg ENNReal.toReal (hmeasure.measure_preimage measurableSet_Icc.nullMeasurableSet)
    _ = ∏ i, (2 * ‖v i‖ / ((n : ℝ) + 1)) := by
      rw [Real.volume_Icc_pi, ENNReal.toReal_prod]
      apply Finset.prod_congr rfl
      intro i _
      rw [Pi.neg_apply, ENNReal.toReal_ofReal (by linarith only [hw i])]
      dsimp [w]
      ring
    _ = _ := by simp [Finset.prod_div_distrib, Finset.prod_mul_distrib]
  rw [hvol_eq, div_le_iff₀ (by positivity)] at hvol
  exact le_of_mul_le_mul_left (a := (2 : ℝ)^n) (by convert hvol using 1; ring) (by positivity)

end

end MmxLean.H
