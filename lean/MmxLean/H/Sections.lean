module

public import MmxLean.H.Packets
public import MmxLean.H.Minkowski
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace MmxLean.H

open Module Submodule Set

noncomputable section

def coefficientCoords {d : ℕ} (v : Fin d → Z2) : RealCoords d × RealCoords d :=
  (fun i ↦ (v i).re, fun i ↦ (v i).im)

def splitPlaces (d : ℕ) : (RealCoords d × RealCoords d) ≃ₗ[ℝ] RealCoords d × RealCoords d where
  toFun z := (fun i ↦ z.1 i + z.2 i * Real.sqrt 2, fun i ↦ z.1 i - z.2 i * Real.sqrt 2)
  invFun z := (fun i ↦ (z.1 i + z.2 i) / 2, fun i ↦ (z.1 i - z.2 i) / (2 * Real.sqrt 2))
  left_inv z := by
    apply Prod.ext <;> funext i <;> dsimp <;>
      field_simp [show Real.sqrt 2 ≠ 0 by positivity] <;> ring
  right_inv z := by
    apply Prod.ext <;> funext i <;> dsimp <;>
      field_simp [show Real.sqrt 2 ≠ 0 by positivity] <;> ring
  map_add' x y := by apply Prod.ext <;> funext i <;> dsimp <;> ring
  map_smul' c x := by apply Prod.ext <;> funext i <;> dsimp <;> ring

def sectionAxes : (RealCoords 2 × RealCoords 2) ≃ₗ[ℝ] SectionSpace :=
  (LinearEquiv.finTwoArrow ℝ ℝ).prodCongr (WithLp.linearEquiv 2 ℝ (RealCoords 2)).symm

def sectionEquiv (Dp Dm : CoordinateChange 2) :
    (RealCoords 2 × RealCoords 2) ≃ₗ[ℝ] SectionSpace :=
  (splitPlaces 2).trans ((Dp.prodCongr Dm).trans sectionAxes)

variable {M : Type*} [AddCommGroup M] [Module Z2 M] (e : Basis (Fin 2) Z2 M)
    (Dp Dm : CoordinateChange 2)

def dualEmbedding : Dual Z2 M →+ SectionSpace :=
  sectionAxes.toLinearMap.toAddMonoidHom.comp ((pairEmbedding σp σm Dp Dm).comp
    (e.constr (M' := Z2) Z2).symm.toLinearMap.toAddMonoidHom)

def embeddedDual : Submodule ℤ SectionSpace :=
  (dualEmbedding e Dp Dm).range.toIntSubmodule

/-- paper: lem:projected-sections -/
private theorem dualEmbedding_eq (φ : Dual Z2 M) :
    dualEmbedding e Dp Dm φ = sectionEquiv Dp Dm (coefficientCoords (fun i ↦ φ (e i))) := by
  have hs : ((fun j ↦ σp (φ (e j))), (fun j ↦ σm (φ (e j)))) =
      splitPlaces 2 (coefficientCoords (fun i ↦ φ (e i))) := by
    apply Prod.ext <;> funext j
    · norm_num [σp, Zsqrtd.toReal, splitPlaces, coefficientCoords]
    · norm_num [σm, σp, Zsqrtd.toReal, splitPlaces, coefficientCoords, starRingEnd_apply, sub_eq_add_neg]
  exact sectionAxes.congr_arg ((Dp.prodCongr Dm).congr_arg hs)

def coefficientBasis (d : ℕ) : Basis (Fin d ⊕ Fin d) ℝ (RealCoords d × RealCoords d) :=
  (Pi.basisFun ℝ (Fin d)).prod (Pi.basisFun ℝ (Fin d))

/-- paper: lem:projected-sections -/
theorem embeddedDual_eq_span :
    embeddedDual e Dp Dm = span ℤ (range ((coefficientBasis 2).map (sectionEquiv Dp Dm))) := by
  let f := sectionEquiv Dp Dm
  let B := coefficientBasis 2
  ext y
  obtain ⟨z, rfl⟩ := f.surjective y
  change (∃ φ, dualEmbedding e Dp Dm φ = f z) ↔ f z ∈ span ℤ (range (B.map f))
  rw [(B.map f).mem_span_iff_repr_mem ℤ]
  have hrepr : (B.map f).repr (f z) = B.repr z := by simp [Basis.map_repr]
  rw [hrepr]
  constructor
  · rintro ⟨φ, hφ⟩
    have hz := f.injective ((dualEmbedding_eq e Dp Dm φ).symm.trans hφ)
    subst z
    rintro (i | i)
    · exact ⟨(φ (e i)).re, rfl⟩
    · exact ⟨(φ (e i)).im, rfl⟩
  · intro h
    have hz₁ (i : Fin 2) : ∃ m : ℤ, (m : ℝ) = z.1 i := h (Sum.inl i)
    have hz₂ (i : Fin 2) : ∃ n : ℤ, (n : ℝ) = z.2 i := h (Sum.inr i)
    choose m hm using hz₁
    choose n hn using hz₂
    let v (i : Fin 2) : Z2 := ⟨m i, n i⟩
    refine ⟨e.constr Z2 v, ?_⟩
    rw [dualEmbedding_eq]
    apply f.congr_arg
    simp only [Basis.constr_basis]
    exact Prod.ext (funext hm) (funext hn)

/-- paper: lem:projected-sections -/
theorem H6 {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (h : 4 * ZLattice.covolume (embeddedDual e Dp Dm) < a * b * r ^ 2) :
    ∃ φ : Dual Z2 M, φ ≠ 0 ∧ dualEmbedding e Dp Dm φ ≠ 0 ∧
      |(dualEmbedding e Dp Dm φ).1.1| ≤ a ∧ |(dualEmbedding e Dp Dm φ).1.2| ≤ b ∧
      ‖(dualEmbedding e Dp Dm φ).2‖ ≤ r := by
  have heq := embeddedDual_eq_span e Dp Dm
  have hvol : 4 * ZLattice.covolume (embeddedDual e Dp Dm) < Real.pi * a * b * r ^ 2 :=
    h.trans_le <| calc
      _ ≤ Real.pi * (a * b * r ^ 2) :=
        le_mul_of_one_le_left (by positivity) (one_le_two.trans Real.two_le_pi)
      _ = _ := by ring
  rw [heq] at hvol
  obtain ⟨z, hz, hne, hx⟩ := section_box_point _ ha hb hr hvol
  rw [← heq] at hz
  obtain ⟨φ, rfl⟩ := hz
  exact ⟨φ, fun hzero ↦ hne (hzero ▸ map_zero _), hne, hx⟩

end

end MmxLean.H
