/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.CoverLiftComplexOrientation
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedComplexOrientation
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CyclicHyperbolicAnnulus
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CyclicHyperbolicAnnulus

/-! The actual normalized half-plane lift of the marked transport preserves
the automatic complex homological orientation. Positivity is proved through
the original analytic covering sheets, not by differentiating that lift.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic TauCeti

namespace OriginalFNMarkedTransport
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {inc : OriginalFNCuffIncidence g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {D₀ : OriginalFNRealization M inc}
    {m : MarkedRiemannSurface.{0, 0} R}
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface} {D : OriginalFNRealization N inc}

/-- Any actual normalized lift preserves the canonical local orientation;
the normalizers act through their actual positive analytic Möbius maps. -/
theorem normalizedLift_comap_complexHomologicalOrientation
    (t : OriginalFNMarkedTransport D₀ m D)
    (Q₀ Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (F : ℍ ≃ₜ ℍ)
    (hF : ∀ z, LiZhongQC.adjustProjection N.halfPlaneCover Q (F z) =
      t.map (LiZhongQC.adjustProjection M.halfPlaneCover Q₀ z)) :
    let H := RiemannSurface.ofManifold ℍ
    let := H.toRiemannAtlas.toChartedSpace
    H.complexHomologicalOrientation.comap F.isOpenEmbedding = H.complexHomologicalOrientation := by
  let H := RiemannSurface.ofManifold ℍ
  let p₀ : ℍ → X := M.halfPlaneCover ∘ Homeomorph.smul Q₀⁻¹
  let p₁ : ℍ → m.carrier := N.halfPlaneCover ∘ Homeomorph.smul Q⁻¹
  have ha₀ : RiemannAnalyticMap H.toRiemannAtlas R.toRiemannAtlas p₀ :=
    M.halfPlaneCover_analytic.comp (realSL_smul_analytic Q₀⁻¹)
  have ha₁ : RiemannAnalyticMap H.toRiemannAtlas m.surface.toRiemannAtlas p₁ :=
    N.halfPlaneCover_analytic.comp (realSL_smul_analytic Q⁻¹)
  have hp₀ : IsLocalHomeomorph p₀ :=
    (M.halfPlaneCover_covering.comp_homeomorph (Homeomorph.smul Q₀⁻¹)).isLocalHomeomorph
  have hp₁ : IsLocalHomeomorph p₁ :=
    (N.halfPlaneCover_covering.comp_homeomorph (Homeomorph.smul Q⁻¹)).isLocalHomeomorph
  have hsq : ∀ z, p₁ (F z) = t.map (p₀ z) := hF
  let := H.toRiemannAtlas.toChartedSpace
  change H.complexHomologicalOrientation.comap F.isOpenEmbedding = H.complexHomologicalOrientation
  ext z : 1
  apply (F.isOpenEmbedding.localOrientationEquiv z 2).injective
  rw [HomologicalOrientation.localOrientationEquiv_comap_apply]
  exact (coverLift_localOrientationEquiv_complex H H R.toRiemannSurface m.surface.toRiemannSurface
    ha₀ ha₁ hp₀ hp₁ t.map F hsq t.localOrientationEquiv_complexHomologicalOrientation z).symm

end OriginalFNMarkedTransport
end LowDimensionalTopology.Geometry.Teichmuller
