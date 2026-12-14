module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMirrorCuffTransport

/-! The original literal mirror admits a negative-orientation native
covering comparison. Its actual matrix is produced through the original
uniformizations rather than recovered from an unspecified metric isometry. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane ComplexConjugate
namespace LowDimensionalTopology.Geometry.Teichmuller.GeneralQC
open Surfaces Hyperbolic LiZhongQC TeichmullerSpace

/-- Keep the actual orientation of the original mirror covering square:
its native lift is a true determinant-one matrix after the axis reflection. -/
theorem originalMirror_exists_negativeSL_cover_square
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (B : HyperbolicSurfaceModel R.toRiemannSurface)
    (C : HyperbolicSurfaceModel
      (originalMirrorNative R.toSourceClosedRS).toRiemannSurface) :
    ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      ∀ u : ℍ, C.halfPlaneCover (A • (UpperHalfPlane.J • u)) = B.halfPlaneCover u := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  obtain ⟨Γ, _hΓ, hp⟩ := B.exists_halfPlaneCover_uniformization
  obtain ⟨Γσ, σ, _, _, hσ, hs₁, hs₂⟩ :=
    bsu24_mirror_group (utm_x_isFuchsian hp) (s27g_actsFreely hp)
  have hps := originalMirrorUpperCover_isUniformization
    R.toSourceClosedRS B.halfPlaneCover hp σ hσ hs₁ hs₂
  obtain ⟨Δ, _hΔ, hq⟩ := C.exists_halfPlaneCover_uniformization
  obtain ⟨A, hA⟩ := RiemannSurface.exists_covering_realSL
    (originalMirrorNative R.toSourceClosedRS).toRiemannSurface hps hq
  refine ⟨A, ?_⟩
  intro u
  have hσJ : σ (UpperHalfPlane.J • u) = u := by
    apply UpperHalfPlane.ext
    rw [hσ, UpperHalfPlane.coe_J_smul]
    simp
  rw [hA, hσJ]

end LowDimensionalTopology.Geometry.Teichmuller.GeneralQC
