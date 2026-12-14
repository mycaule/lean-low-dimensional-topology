/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNClosedPantsClockCorrection
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open TauCeti

/-- Correct an actual closed-pants comparison to three prescribed
boundary maps. Positivity is tested on the actual difference from the
initial map; all collars are produced internally. The resulting map remains
homotopic to the initial map and agrees with it on an actual interior open
neighbourhood. -/
theorem exists_closed_pants_homeomorph_matching_boundaries
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y]
    (E : Y ≃ₜ pantsClosedPlanarRegion) (F : X ≃ₜ Y)
    (A : Fin 3 → Set X) (B : Fin 3 → Set Y)
    (hB : ∀ i y, y ∈ B i ↔ (E y).val ∈ pantsModelBoundaryCircle i)
    (hF : ∀ i x, x ∈ A i ↔ F x ∈ B i)
    (b : ∀ i, A i ≃ₜ B i)
    (hdeg : ∀ i, Homeomorph.circleOrientationHom
      ((closedPantsLabelledBoundaryCircleHomeomorph E B hB i).symm.trans
        (((F.subtype (hF i)).symm.trans (b i)).trans
          (closedPantsLabelledBoundaryCircleHomeomorph E B hB i))) = 1) :
    ∃ G : X ≃ₜ Y,
      (∀ i (x : A i), G x.val = (b i x).val) ∧
      ContinuousMap.Homotopic (F : C(X, Y)) (G : C(X, Y)) ∧
      ∃ V : Set X, IsOpen V ∧ F.symm (E.symm pantsClosedOrigin) ∈ V ∧
        ∀ x ∈ V, G x = F x := by
  let α (i : Fin 3) := (F.subtype (hF i)).symm.trans (b i)
  obtain ⟨Ψ, hb, V, hV, h0V, hfix⟩ :=
    exists_labelled_closed_pants_boundary_correction E B hB α hdeg
  let G := F.trans Ψ.finalHomeomorph
  refine ⟨G, ?_, ?_, F ⁻¹' V, hV.preimage F.continuous, ?_, ?_⟩
  · intro i x
    have hh := hb i ((F.subtype (hF i)) x)
    change Ψ.finalHomeomorph (F x.val) = (α i ((F.subtype (hF i)) x)).val at hh
    change Ψ.finalHomeomorph (F x.val) = (b i x).val
    simpa only [α, Homeomorph.trans_apply, Homeomorph.symm_apply_apply] using hh
  · have hh := (Ψ.isotopic (f := ContinuousMap.ofClass F) F.isEmbedding).homotopic
    have he : Ψ.final.comp (F : C(X, Y)) = (G : C(X, Y)) := by
      ext x
      change Ψ.final (F x) = Ψ.finalHomeomorph (F x)
      exact (Ψ.finalHomeomorph_apply (F x)).symm
    rwa [he] at hh
  · change F (F.symm (E.symm pantsClosedOrigin)) ∈ V
    rwa [F.apply_symm_apply]
  · intro x hx
    change Ψ.finalHomeomorph (F x) = F x
    simpa only [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply] using hfix 1 (F x) hx

end LowDimensionalTopology.Geometry.Surfaces
