module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalAnticonformalFixedPointLift
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffReflectionClock

/-!
# Lift an actual projected axis reversal and transport the original cuff phase

The supplied projection identity reverses the same actual unit-speed axis.
Its midpoint is a fixed point of the given original involution. The
isometric lift fixing that specified point agrees along the whole axis
with the reversed parameter, by covering-lift uniqueness on the real line.

The existing original-clock and BV-phase theorem then applies to the same
two ordered feet. The projected reversal remains a genuine geometric
hypothesis; it is not inferred from involutivity alone.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic LiZhongQC

/-- An actual projected reversal of the same unit-speed axis has an
isometric lift which realizes that reversal at every real parameter. -/
theorem HyperbolicSurfaceModel.exists_axisReversingLift_of_projectedReversal
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (B : HyperbolicSurfaceModel R.toRiemannSurface) (J : X ≃ₜ X)
    (hJ : @IsAnticonformalInvolution X inferInstance R.toRiemannAtlas.toChartedSpace J)
    {γ : ℝ → ℍ} (hγ : IsHGeodesicParam γ) (s₀ : ℝ)
    (hreverse : ∀ s : ℝ,
      B.halfPlaneCover (γ (2 * s₀ - s)) = J (B.halfPlaneCover (γ s))) :
    ∃ ι : ℍ ≃ᵢ ℍ,
      (∀ z : ℍ, B.halfPlaneCover (ι z) = J (B.halfPlaneCover z)) ∧
      ∀ s : ℝ, ι (γ s) = γ (2 * s₀ - s) := by
  let x := B.halfPlaneCover (γ s₀)
  have hfix : J x = x := by
    have h := hreverse s₀
    rw [show 2 * s₀ - s₀ = s₀ by ring] at h
    exact h.symm
  obtain ⟨ι, hcover, hιfix⟩ :=
    HyperbolicSurfaceModel.exists_originalAnticonformal_isometricLift_fixed
      R B J hJ x hfix (γ s₀) rfl
  have hline : (fun s : ℝ => ι (γ s)) = (fun s : ℝ => γ (2 * s₀ - s)) := by
    apply B.halfPlaneCover_covering.eq_of_comp_eq
      (ι.continuous.comp hγ.1.continuous)
      (hγ.1.continuous.comp (continuous_const.sub continuous_id)) ?_ s₀ ?_
    · funext s
      change B.halfPlaneCover (ι (γ s)) = B.halfPlaneCover (γ (2 * s₀ - s))
      rw [hcover, hreverse]
    · change ι (γ s₀) = γ (2 * s₀ - s₀)
      rw [hιfix, show 2 * s₀ - s₀ = s₀ by ring]
  exact ⟨ι, hcover, fun s => congrFun hline s⟩

/-- The actual projected axis-reversal identity gives inversion of the
full original BV phase of the same two ordered image feet. The actual
covering isometry and its reversed original clock are supplied internally. -/
theorem originalCuffTwistPhase_of_projected_axis_reversal
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {B : HyperbolicSurfaceModel R.toRiemannSurface}
    (q : OriginalClosedGeodesic B)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (J : X ≃ₜ X)
    (hJ : @IsAnticonformalInvolution X inferInstance R.toRiemannAtlas.toChartedSpace J)
    (hJcuff : J '' range q.curve = range q.curve)
    {γ : ℝ → ℍ} {κ : ℝ → ℝ}
    (hγ : IsHGeodesicParam γ) (hκcont : Continuous κ) (hκmono : StrictMono κ)
    (hproj : ∀ t : ℝ, B.halfPlaneCover (γ (κ t)) = q.curve t)
    (hperiod : ∀ t : ℝ, κ (t + 1) = κ t + q.length.toReal)
    (s₀ : ℝ)
    (hreverse : ∀ s : ℝ,
      B.halfPlaneCover (γ (2 * s₀ - s)) = J (B.halfPlaneCover (γ s)))
    (c₀ c₁ : range q.curve) :
    originalCuffTwistPhase q hq (originalCuffReflectionFoot q J hJcuff c₀)
        (originalCuffReflectionFoot q J hJcuff c₁) =
      (originalCuffTwistPhase q hq c₀ c₁)⁻¹ := by
  obtain ⟨ι, hcover, hline⟩ :=
    HyperbolicSurfaceModel.exists_axisReversingLift_of_projectedReversal R B J hJ hγ s₀ hreverse
  exact originalCuffTwistPhase_of_axis_reflection q hq J hJcuff ι hcover
    hγ hκcont hκmono hproj hperiod (2 * s₀) hline c₀ c₁

end LowDimensionalTopology.Geometry.Surfaces
