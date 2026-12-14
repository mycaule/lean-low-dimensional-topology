module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsReflectionAxes
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsExtensionProjection
/-! The entire kernel preimage under the independent actual model stored
in the original FN record is genuinely preconnected and nonempty. This uses
the exact original chosen-component preimage and the existing same-atlas SL
covering comparison; it does not assume a connected lift certificate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
  {globalCuff : Fin 3 → OriginalClosedGeodesic M}

theorem OriginalFNIntrinsicPants.halfPlane_kernel_preconnected
    (D : OriginalFNIntrinsicPants M C globalCuff) :
    IsPreconnected (D.model.halfPlaneCover ⁻¹' D.kernel) ∧
      (D.model.halfPlaneCover ⁻¹' D.kernel).Nonempty := by
  let B : HyperbolicSurfaceModel D.riemannSurface := pantsNielsenExtensionModel M C D.seed
  let coord : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  obtain ⟨ΓN, _hΓN, hpN⟩ := D.model.exists_halfPlaneCover_uniformization
  obtain ⟨ΓB, _hΓB, hpB⟩ := B.exists_halfPlaneCover_uniformization
  obtain ⟨A, hA⟩ := D.riemannSurface.exists_covering_realSL hpN hpB
  let e : ℍ ≃ₜ extendedUnitDisc := (hSLIsometry A).toHomeomorph.trans coord
  let V := connectedComponentIn (M.discCover ⁻¹' C) D.seed.val
  have hpre : D.model.halfPlaneCover ⁻¹' D.kernel = e ⁻¹' V := by
    change D.model.halfPlaneCover ⁻¹' D.kernel =
      e ⁻¹' connectedComponentIn (M.discCover ⁻¹' C) D.seed.val
    rw [← pantsNielsenExtensionModel_preimage_kernel M C D.seed]
    ext u
    change D.model.halfPlaneCover u ∈ D.kernel ↔ B.discCover (coord (A • u)) ∈ D.kernel
    change D.model.halfPlaneCover u ∈ D.kernel ↔ B.halfPlaneCover (A • u) ∈ D.kernel
    rw [hA]
  rw [hpre]
  refine ⟨e.isPreconnected_preimage.mpr isPreconnected_connectedComponentIn, ?_⟩
  refine ⟨e.symm D.seed.val, ?_⟩
  change e (e.symm D.seed.val) ∈ V
  rw [e.apply_symm_apply]
  exact mem_connectedComponentIn D.seed.property
end LowDimensionalTopology.Geometry.Teichmuller
