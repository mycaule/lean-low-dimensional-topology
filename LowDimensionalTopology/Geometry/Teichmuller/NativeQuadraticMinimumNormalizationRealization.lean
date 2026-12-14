module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticSourceSmoothTrace
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticMinimumNormalization

/-!
# Smooth normalization of the original finite minimum without a regularity input

The source-smooth construction supplies the single original
`QuadraticGeodesicSourceSmoothTrace` input to the existing normalization
consumer. Its weighted-length argument and exact output contract are retained.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- The original finite minimum has a smooth representative with its same
trace, original minimum property, and non-pausing native local geodesicity. -/
theorem native_finite_minimum_smooth_normalization
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (γ : Path a b), a ≠ b →
        phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) γ < ⊤ →
        (∀ η : Path a b, phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) γ ≤
          phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) η) →
        ∃ δ : Path a b,
          HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface δ ∧
          IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) δ ∧
          (∀ η : Path a b, phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) δ ≤
            phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) η) ∧
          Set.range δ = Set.range γ := by
  exact normalize_native_finite_minimum R q hq
    (quadraticGeodesicSourceSmoothTrace R q hq (Γ := Γ) (p := p))

end LowDimensionalTopology.Geometry.Teichmuller
