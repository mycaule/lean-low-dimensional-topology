module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffIsometricTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsLiftNormalization
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.UniformizationCoveringIsometry
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalNativeReflectionMarkedLength

/-!
# The actual mirror model preserves the original cuff BV phase

The two models have the same carrier and literal mirror atlases. Their actual
uniformizations construct a covering isometry, rather than assuming one as a
certificate. Thus the same original cuff and the same two ordered actual feet
have equal full BV phases on the mirror model. Copy permutations and oriented
cuff reversal for the marked FN reflection remain separate geometric steps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.GeneralQC
open Surfaces Hyperbolic LiZhongQC TeichmullerSpace

/-- Two given original/mirror models have an actual isometry of their covers
above the identity of the unchanged surface carrier. -/
theorem originalMirror_exists_covering_isometry
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (B : HyperbolicSurfaceModel R.toRiemannSurface)
    (C : HyperbolicSurfaceModel
      (originalMirrorNative R.toSourceClosedRS).toRiemannSurface) :
    ∃ ι : ℍ ≃ᵢ ℍ, ∀ z, C.halfPlaneCover (ι z) = B.halfPlaneCover z := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  obtain ⟨Γ, _, hp⟩ := B.exists_halfPlaneCover_uniformization
  obtain ⟨Γσ, σ, _, _, hσ, hs₁, hs₂⟩ :=
    bsu24_mirror_group (utm_x_isFuchsian hp) (s27g_actsFreely hp)
  have hps := originalMirrorUpperCover_isUniformization
    R.toSourceClosedRS B.halfPlaneCover hp σ hσ hs₁ hs₂
  obtain ⟨Δ, _, hq⟩ := C.exists_halfPlaneCover_uniformization
  obtain ⟨a, ha⟩ := RiemannSurface.exists_covering_isometry
    (originalMirrorNative R.toSourceClosedRS).toRiemannSurface hps hq
  let ρ : ℍ ≃ᵢ ℍ := halfPlaneLineReflectionIsometry (.vertical 0)
  have hρ (z : ℍ) : ρ z = σ z := by
    apply UpperHalfPlane.ext
    change (verticalReflection 0 z : ℂ) = (σ z : ℂ)
    rw [verticalReflection_coe, hσ]
    simp
  have hσσ (z : ℍ) : σ (σ z) = z := by
    apply UpperHalfPlane.ext
    rw [hσ, hσ]
    simp
  refine ⟨ρ.trans a, ?_⟩
  intro z
  change C.halfPlaneCover (a (ρ z)) = B.halfPlaneCover z
  rw [ha, hρ, hσσ]

/-- The literal mirror keeps the complete original BV phase of the same
curve and ordered feet; no extra covering-isometry premise is required. -/
theorem originalMirror_cuffTwistPhase
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {B : HyperbolicSurfaceModel R.toRiemannSurface}
    {C : HyperbolicSurfaceModel
      (originalMirrorNative R.toSourceClosedRS).toRiemannSurface}
    (q : OriginalClosedGeodesic B) (r : OriginalClosedGeodesic C)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
    (hcurve : ∀ t, r.curve t = q.curve t) :
    r.length = q.length ∧ ∀ c₀ c₁ : range q.curve,
      originalCuffTwistPhase r hr (originalCuffMappedFoot q r id hcurve c₀)
        (originalCuffMappedFoot q r id hcurve c₁) = originalCuffTwistPhase q hq c₀ c₁ := by
  obtain ⟨ι, hι⟩ := originalMirror_exists_covering_isometry R B C
  exact originalCuffTwistPhase_of_covering_isometry q r hq hr id ι hι hcurve


/-- Actual mirror realizations with the same oriented cuffs and ordered seam
feet have the same literal FN phase. The foot equations are about the actual
projected seam starts; no phase equality is assumed. -/
theorem originalMirror_FNPhase_eq_of_ordered_feet
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {B : HyperbolicSurfaceModel R.toRiemannSurface}
    {C : HyperbolicSurfaceModel
      (originalMirrorNative R.toSourceClosedRS).toRiemannSurface}
    {g : ℕ} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization B inc) (E : OriginalFNRealization C inc)
    (hcurve : ∀ j t, (E.cuff j).curve t = (D.cuff j).curve t)
    (hfeet : ∀ s, (E.foot s).val = (D.foot s).val)
    (j : Fin (3 * g - 3)) : E.phase j = D.phase j := by
  have h0 : E.foot (j, 0) = originalCuffMappedFoot (D.cuff j) (E.cuff j) id
      (hcurve j) (D.foot (j, 0)) := Subtype.ext (hfeet (j, 0))
  have h1 : E.foot (j, 1) = originalCuffMappedFoot (D.cuff j) (E.cuff j) id
      (hcurve j) (D.foot (j, 1)) := Subtype.ext (hfeet (j, 1))
  unfold OriginalFNRealization.phase
  rw [h0, h1]
  exact (originalMirror_cuffTwistPhase R (D.cuff j) (E.cuff j)
    (D.simple j) (E.simple j) (hcurve j)).2 _ _

/-- For actual mirror realizations with the same oriented cuffs, swapping the
actual two incident-copy feet inverts the literal FN phase. This keeps the
copy-order issue separate from reversal of the cuff's own orientation. -/
theorem originalMirror_FNPhase_inv_of_swapped_feet
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {B : HyperbolicSurfaceModel R.toRiemannSurface}
    {C : HyperbolicSurfaceModel
      (originalMirrorNative R.toSourceClosedRS).toRiemannSurface}
    {g : ℕ} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization B inc) (E : OriginalFNRealization C inc)
    (hcurve : ∀ j t, (E.cuff j).curve t = (D.cuff j).curve t)
    (hfeet0 : ∀ j, (E.foot (j, 0)).val = (D.foot (j, 1)).val)
    (hfeet1 : ∀ j, (E.foot (j, 1)).val = (D.foot (j, 0)).val)
    (j : Fin (3 * g - 3)) : E.phase j = (D.phase j)⁻¹ := by
  have h0 : E.foot (j, 0) = originalCuffMappedFoot (D.cuff j) (E.cuff j) id
      (hcurve j) (D.foot (j, 1)) := Subtype.ext (hfeet0 j)
  have h1 : E.foot (j, 1) = originalCuffMappedFoot (D.cuff j) (E.cuff j) id
      (hcurve j) (D.foot (j, 0)) := Subtype.ext (hfeet1 j)
  unfold OriginalFNRealization.phase
  rw [h0, h1, (originalMirror_cuffTwistPhase R (D.cuff j) (E.cuff j)
    (D.simple j) (E.simple j) (hcurve j)).2]
  exact originalCuffTwistPhase_reverse (D.cuff j) (D.simple j) _ _

/-- For every actual intrinsic pants choice of the reference FN realization,
the given pants-preserving reflection has a lift preserving that exact
chosen component. This constructs the lift rather than requiring a marking
or component-lift certificate. -/
theorem originalFN_exists_component_preserving_reflection_lift
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    {g : ℕ} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc) (J : X ≃ₜ X)
    (hJ : @LiZhongQC.IsAnticonformalInvolution X inferInstance
      R.toRiemannAtlas.toChartedSpace J)
    (hJpants : ∀ a, J '' (D₀.component a).val = (D₀.component a).val)
    (a : Fin (2 * g - 2)) :
    ∃ f : extendedUnitDisc ≃ₜ extendedUnitDisc,
      (∀ u, M.discCover (f u) = J (M.discCover u)) ∧
      f '' connectedComponentIn (M.discCover ⁻¹' (D₀.component a).val)
        (D₀.pants a).seed.val =
        connectedComponentIn (M.discCover ⁻¹' (D₀.component a).val)
          (D₀.pants a).seed.val := by
  exact M.exists_originalPants_preserving_discLift R (D₀.component a).val
    (D₀.pants a).pants (D₀.pants a).seed J hJ (hJpants a)

end LowDimensionalTopology.Geometry.Teichmuller.GeneralQC
