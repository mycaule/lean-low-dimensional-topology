module

public import LowDimensionalTopology.Geometry.Teichmuller.MetricLieVariation
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalClosedVectorFieldLocalVariation

/-! # The native metric Lie derivative -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces
universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)

namespace SmoothSurfaceMetric

/-- The existing native Lie tensor with its original variation input supplied. -/
abbrev originalNativeMetricLie (g : SmoothSurfaceMetric R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X) → SmoothSymmetricTwoTensor R :=
  nativeMetricLie R g

/-- Supplying the proved variation input preserves the existing selected tensor. -/
theorem originalNativeMetricLie_eq
    (g : SmoothSurfaceMetric R.toRiemannSurface) :
    originalNativeMetricLie R g = nativeMetricLie R g := rfl

/-- The same native tensor has the full formula in every original chart. -/
theorem originalNativeMetricLie_hasOriginalCoordinates
    (g : SmoothSurfaceMetric R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X),
      HasOriginalMetricLieCoordinates R g V (originalNativeMetricLie R g V) :=
  nativeMetricLie_hasOriginalCoordinates R g

/-- The chosen tensor comes from an actual family with the same native
velocity and the literal pullback derivative on all original tangent pairs. -/
theorem originalNativeMetricLie_localVariation (g : SmoothSurfaceMetric R.toRiemannSurface) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ∀ V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X),
      ∃ ε : ℝ, 0 < ε ∧
        ∃ Phi : ℝ → ↥(OrientedSurfaceAut.homotopyIdentitySubgroup R),
          (∀ x, (Phi 0).val.smooth.toHomeomorph x = x) ∧
          ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
            (fun p : ℝ × X => (Phi p.1).val.smooth.toHomeomorph p.2)
            (Ioo (-ε) ε ×ˢ univ) ∧
          (∀ (e : OriginalComplexChart R.toRiemannSurface) (x : X)
              (hx : x ∈ e.val.source),
            HasDerivAt (fun t : ℝ => e.val ((Phi t).val.smooth.toHomeomorph x))
              (SmoothSurfaceEquiv.originalChartDifferentialEquiv e x hx (V x)) 0) ∧
          ∀ (x : X) (a b : RealSurfaceTangent R.toRiemannSurface x),
            HasDerivAt (fun t : ℝ => (pullback (Phi t).val.smooth g).inner x a b)
              ((originalNativeMetricLie R g V).val x a b) 0 :=
  nativeMetricLie_localVariation R g

/-- Every smooth family with the same initial native velocity gives this
same literal pullback derivative on the original tangent spaces. -/
theorem originalNativeMetricLie_hasDerivAt_of_sameVelocity
    (g : SmoothSurfaceMetric R.toRiemannSurface)
    (Phi : ℝ → SmoothSurfaceEquiv R.toRiemannSurface R.toRiemannSurface)
    (hzero : ∀ x : X, (Phi 0).toHomeomorph x = x) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    (∀ x : X, ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × X => (Phi p.1).toHomeomorph p.2) (0, x)) →
    ∀ V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X),
      (∀ (e : OriginalComplexChart R.toRiemannSurface)
          (x : X) (hx : x ∈ e.val.source),
        HasDerivAt (fun t : ℝ => e.val ((Phi t).toHomeomorph x))
          (SmoothSurfaceEquiv.originalChartDifferentialEquiv e x hx (V x)) 0) →
      ∀ (x : X) (a b : RealSurfaceTangent R.toRiemannSurface x),
        HasDerivAt (fun t : ℝ => (pullback (Phi t) g).inner x a b)
          ((originalNativeMetricLie R g V).val x a b) 0 :=
  nativeMetricLie_hasDerivAt_of_sameVelocity R
    g Phi hzero

end SmoothSurfaceMetric

end LowDimensionalTopology.Geometry.Teichmuller
