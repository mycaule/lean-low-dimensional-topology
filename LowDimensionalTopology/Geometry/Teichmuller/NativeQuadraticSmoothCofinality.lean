module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLiftedFiniteMinimum
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticMinimumNormalizationRealization
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticPiecewiseSmoothDistance
public import LowDimensionalTopology.Statements.Teichmuller.QuadraticSmoothCarrierInputs

/-!
# Original smooth cofinality from an attained native minimum

For distinct fixed endpoints, the existing actual lifted finite minimum
and its smooth normalization give a smooth competitor no longer than any
supplied path. On the diagonal the original constant path has length zero.
The original epsilon-cofinality proposition follows with all its original
objects and parameters. No approximation construction is required.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- The exact original smooth-cofinality proposition follows from the
actual attained minimum and the actual source-smooth normalization. -/
theorem nativeQuadraticSmoothCofinality :
    LowDimensionalTopology.Unproved.Teichmuller.NativeQuadraticSmoothCofinality := by
  classical
  intro X _ R _g _hg _hgenus q hq Γ p
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b γ _hfinite ε _hε
  by_cases hab : a = b
  · subst b
    refine ⟨Path.refl a, hasPiecewiseSmoothChartSubdivision_refl upperHalfNativeSurface a, ?_⟩
    exact (quadraticLengthPath_refl upperHalfNativeSurface qH a).le.trans bot_le
  · obtain ⟨η, hηfinite, hηmin⟩ := exists_native_lifted_finite_minimum R q hq hp a b
    obtain ⟨δ, hδsm, _hδgeo, hδmin, _hδrange⟩ :=
      native_finite_minimum_smooth_normalization R q hq hp η hab hηfinite hηmin
    exact ⟨δ, hδsm, (hδmin γ).trans le_self_add⟩

end LowDimensionalTopology.Geometry.Teichmuller
