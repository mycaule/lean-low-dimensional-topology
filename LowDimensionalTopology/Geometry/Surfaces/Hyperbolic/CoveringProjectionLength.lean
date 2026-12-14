module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AxisPowerLoops
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.RectifiableLiftBounds

/-! Two original hyperbolic surface covers with the same half-plane lift
preserve actual chartwise rectifiability and full BV length under their
commuting projection. This is the common proof formerly specialized to
cyclic quotients; no global injectivity or compactness is required. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval ENNReal
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {R : RiemannSurface X} {S : RiemannSurface Y}
  (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)
  (f : C(Y, X)) (hcover : ∀ z : ℍ, f (N.halfPlaneCover z) = M.halfPlaneCover z)

include hcover

/-- The same actual lifted path tests rectifiability in both original atlases. -/
theorem rectifiable_iff_of_halfPlaneCover_square (α : C(I, Y)) :
    S.toRiemannAtlas.IsRectifiableCurve α ↔
      R.toRiemannAtlas.IsRectifiableCurve (f.comp α) := by
  obtain ⟨z, hz⟩ := N.halfPlaneCover_surjective (α 0)
  let e := N.halfPlaneCover_covering.liftPath α z hz.symm
  have he (t : I) : N.halfPlaneCover (e t) = α t :=
    congrFun (N.halfPlaneCover_covering.liftPath_lifts α z hz.symm) t
  let u : ℝ → ℍ := fun t => e (projIcc 0 1 zero_le_one t)
  have hu : Continuous u := e.continuous.comp continuous_projIcc
  have hNproj : N.halfPlaneCover ∘ u =
      (fun t : ℝ => α (projIcc 0 1 zero_le_one t)) := funext fun t => he _
  have hMproj : M.halfPlaneCover ∘ u =
      (fun t : ℝ => (f.comp α) (projIcc 0 1 zero_le_one t)) := by
    funext t
    exact (hcover (u t)).symm.trans (congrArg f (he _))
  have hN := N.boundedVariation_iff_chartwiseBV (a := 0) (b := 1) hu.continuousOn
  have hM := M.boundedVariation_iff_chartwiseBV (a := 0) (b := 1) hu.continuousOn
  rw [hNproj] at hN
  rw [hMproj] at hM
  exact hN.symm.trans hM

/-- Both full lengths are the weighted BV length of the same true covering lift. -/
theorem rectifiableCurveLength_eq_of_halfPlaneCover_square (α : C(I, Y))
    (hN : S.toRiemannAtlas.IsRectifiableCurve α)
    (hM : R.toRiemannAtlas.IsRectifiableCurve (f.comp α)) :
    N.rectifiableCurveLength ⟨α, hN⟩ = M.rectifiableCurveLength ⟨f.comp α, hM⟩ := by
  let q : RiemannSurfaceRectifiableCurvePiece S := ⟨α, hN⟩
  obtain ⟨ha, hb, hpos, hproj⟩ := N.rectifiableCurveLift_spec q
  symm
  exact M.rectifiableCurveLength_eq_of_lift ⟨f.comp α, hM⟩
    (N.rectifiableCurveLift q) ha hb hpos
    (fun t => (hcover _).symm.trans (congrArg f (hproj t)))

end LowDimensionalTopology.Geometry.Surfaces
