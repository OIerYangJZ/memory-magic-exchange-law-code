module

public import MmxLean.H.Heights
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

namespace MmxLean.H

open Module Submodule Set

noncomputable section

instance : IsDomain Z2 :=
  Function.Injective.isDomain σp (Zsqrtd.toReal_injective (by decide) two_nonsquare)

abbrev K := FractionRing Z2

def κp : K →+* ℝ :=
  IsFractionRing.lift (K := K) (g := σp) (Zsqrtd.toReal_injective (by decide) two_nonsquare)

def κm : K →+* ℝ := IsFractionRing.lift (K := K) (g := σm)
  ((Zsqrtd.toReal_injective (by decide) two_nonsquare).comp star_injective)

abbrev RealCoords (d : ℕ) := Fin d → ℝ
abbrev CoordinateChange (d : ℕ) := RealCoords d ≃ₗ[ℝ] RealCoords d

def atPlace {R : Type*} [CommRing R] {d : ℕ} (σ : R →+* ℝ) (D : CoordinateChange d) :
    (Fin d → R) →ₛₗ[σ] RealCoords d where
  toFun v := D (σ ∘ v)
  map_add' v w := by
    rw [← map_add]
    congr 1
    funext j
    exact map_add σ _ _
  map_smul' t v := by
    rw [← map_smul]
    congr 1
    funext j
    exact map_mul σ _ _

def pairEmbedding {R : Type*} [CommRing R] {d : ℕ} (p m : R →+* ℝ)
    (Dp Dm : CoordinateChange d) : (Fin d → R) →+ RealCoords d × RealCoords d :=
  (atPlace p Dp).toAddMonoidHom.prod (atPlace m Dm).toAddMonoidHom

def packetLattice {d : ℕ} (Dp Dm : CoordinateChange d) : AddSubgroup (RealCoords d × RealCoords d) :=
  (pairEmbedding σp σm Dp Dm).range

def packetSubspace {d : ℕ} (Dp Dm : CoordinateChange d) (W : Submodule K (Fin d → K)) :
    AddSubgroup (RealCoords d × RealCoords d) :=
  W.toAddSubgroup.map (pairEmbedding κp κm Dp Dm)

/-- paper: lem:packet-coords -/
private theorem atPlace_mem_span {d k : ℕ} {W : Submodule K (Fin d → K)}
    (b : Basis (Fin k) K W) (σ : K →+* ℝ) (D : CoordinateChange d) (w : W) :
    atPlace σ D (w : Fin d → K) ∈
      span ℝ (range fun j ↦ atPlace σ D (b j : Fin d → K)) := by
  let f := (atPlace σ D).comp W.subtype
  let P := span ℝ (range fun j ↦ atPlace σ D (b j : Fin d → K))
  have h : (⊤ : Submodule K W) ≤ P.comap f := by
    rw [← b.span_eq, span_le]
    rintro _ ⟨j, rfl⟩
    exact subset_span (mem_range_self j)
  exact h (show w ∈ (⊤ : Submodule K W) from trivial)

-- The field dimension k is i - 1, so a packet has 2 * k + 1 vectors.
/-- paper: lem:packet-coords -/
theorem H4 {d : ℕ} (Dp Dm : CoordinateChange d) (W : Submodule K (Fin d → K)) :
    finrank ℝ (span ℝ ((packetLattice Dp Dm ⊓ packetSubspace Dp Dm W :
      AddSubgroup (RealCoords d × RealCoords d)) : Set (RealCoords d × RealCoords d))) ≤
      2 * finrank K W ∧
    ∀ v : Fin (2 * finrank K W + 1) → RealCoords d × RealCoords d,
      (∀ j, v j ∈ packetLattice Dp Dm) → LinearIndependent ℝ v →
        ∃ j, v j ∉ packetSubspace Dp Dm W := by
  let b := finBasis K W
  let P := span ℝ (range fun j ↦ atPlace κp Dp (b j : Fin d → K))
  let N := span ℝ (range fun j ↦ atPlace κm Dm (b j : Fin d → K))
  let I := packetLattice Dp Dm ⊓ packetSubspace Dp Dm W
  have hsub : span ℝ (I : Set (RealCoords d × RealCoords d)) ≤ P.prod N := by
    apply span_le.mpr
    rintro z ⟨_, w, hw, rfl⟩
    exact ⟨atPlace_mem_span b κp Dp ⟨w, hw⟩, atPlace_mem_span b κm Dm ⟨w, hw⟩⟩
  have hp : finrank ℝ P ≤ finrank K W := by
    simpa only [Set.finrank, Fintype.card_fin, P] using finrank_range_le_card (R := ℝ) (fun j ↦ atPlace κp Dp (b j : Fin d → K))
  have hm : finrank ℝ N ≤ finrank K W := by
    simpa only [Set.finrank, Fintype.card_fin, N] using finrank_range_le_card (R := ℝ) (fun j ↦ atPlace κm Dm (b j : Fin d → K))
  have hdim : finrank ℝ (span ℝ (I : Set (RealCoords d × RealCoords d))) ≤ 2 * finrank K W := calc
    _ ≤ finrank ℝ (P.prod N) := finrank_mono hsub
    _ = finrank ℝ P + finrank ℝ N := (P.prodEquiv N).finrank_eq.trans (Module.finrank_prod ..)
    _ ≤ _ := by omega
  refine ⟨hdim, fun v hv hli ↦ ?_⟩
  by_contra! hall
  have hle : span ℝ (range v) ≤ span ℝ (I : Set (RealCoords d × RealCoords d)) :=
    span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨hv j, hall j⟩)
  have h := (Submodule.finrank_mono hle).trans hdim
  rw [finrank_span_eq_card hli, Fintype.card_fin] at h
  omega

end

end MmxLean.H
