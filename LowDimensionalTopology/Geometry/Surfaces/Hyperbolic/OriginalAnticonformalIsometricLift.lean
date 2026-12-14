module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMirrorReferenceMobius
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HalfPlaneUniformization
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.NativeLineReflections

/-!
# An isometric lift of the same given original anticonformal involution

The existing mirror-reference lift retains the specified original map `J`.
Its conformal matrix description, composed with the actual minus-conjugation
isometry, gives an isometry above `J` through the very same covering.

The original model's existing uniformization supplies the final covering
interface. No cuff, pants kernel, incidence label or seam foot is changed
or identified by this construction. The lift is not asserted to have order
two or to reflect in any specified hyperbolic line.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex
open scoped UpperHalfPlane ComplexConjugate

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic LiZhongQC Teichmuller.GeneralQC

/-- The specified anticonformal involution has an actual isometric lift
through the same supplied original uniformization. -/
theorem originalAnticonformalInvolution_exists_isometricLift
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (J : X ≃ₜ X)
    (hJ : @IsAnticonformalInvolution X inferInstance R.toRiemannAtlas.toChartedSpace J) :
    ∃ ι : ℍ ≃ᵢ ℍ, ∀ z : ℍ, p (ι z) = J (p z) := by
  classical
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  have hΓ : IsFuchsian Γ := LiZhongQC.utm_x_isFuchsian hp
  let E := bsu24_mirror_group hΓ (s27g_actsFreely hp)
  let Eσ := Classical.choose_spec E
  let σ := Classical.choose Eσ
  let hs := Classical.choose_spec Eσ
  obtain ⟨wJ, hwJ⟩ := originalMirror_referenceLift R hΓ hp J
  change IsLift (fun τ => p (σ τ)) p J.symm wJ at hwJ
  obtain ⟨A, hA⟩ := originalMirror_referenceLift_mobius R hp hΓ J hJ wJ hwJ
  let ρ : ℍ ≃ᵢ ℍ := halfPlaneLineReflectionIsometry (.vertical 0)
  have hρ (z : ℍ) : ρ z = σ z := by
    apply UpperHalfPlane.ext
    change (verticalReflection 0 z : ℂ) = (σ z : ℂ)
    rw [verticalReflection_coe, hs.2.2.1]
    simp
  have hσσ (z : ℍ) : σ (σ z) = z := by
    apply UpperHalfPlane.ext
    rw [hs.2.2.1, hs.2.2.1]
    simp
  have hJinv (x : X) : J.symm x = J x := by
    apply J.injective
    rw [J.apply_symm_apply, hJ.1]
  refine ⟨ρ.trans (hSLIsometry A), ?_⟩
  intro z
  change p (A • ρ z) = J (p z)
  rw [hρ z, ← hA (σ z), hwJ (σ z)]
  change J.symm (p (σ (σ z))) = J (p z)
  rw [hσσ z, hJinv]

/-- The actual half-plane projection of the given original hyperbolic model
admits an isometric lift of the same supplied anticonformal involution. -/
theorem HyperbolicSurfaceModel.exists_originalAnticonformal_isometricLift
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (B : HyperbolicSurfaceModel R.toRiemannSurface) (J : X ≃ₜ X)
    (hJ : @IsAnticonformalInvolution X inferInstance R.toRiemannAtlas.toChartedSpace J) :
    ∃ ι : ℍ ≃ᵢ ℍ, ∀ z : ℍ, B.halfPlaneCover (ι z) = J (B.halfPlaneCover z) := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hdeck, hp⟩ := B.exists_halfPlaneCover_uniformization
  exact originalAnticonformalInvolution_exists_isometricLift R hp J hJ

end LowDimensionalTopology.Geometry.Surfaces
