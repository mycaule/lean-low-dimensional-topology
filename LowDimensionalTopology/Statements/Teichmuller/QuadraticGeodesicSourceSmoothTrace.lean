module

public import LowDimensionalTopology.Statements.Teichmuller.QuadraticSmoothCarrierInputs
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLocalGeodesic

/-!
# Smooth normalization of an actual finite quadratic minimum

The classical input supplies a smooth non-pausing representative and the
actual continuous monotone change of parameter of the original minimum.
It asserts no angle bound, length identity, local geodesicity or uniqueness.
Length transport and minimization of the new representative are proved by
the consumers from the original weighted integral.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane ENNReal

namespace LowDimensionalTopology.Unproved.Teichmuller
open Geometry.Surfaces Geometry.Teichmuller LiZhongQC

/-- A finite actual minimum between distinct endpoints admits a smooth
non-pausing clock. Its original clock factors through the new path by an
actual continuous monotone endpoint-preserving map. -/
def QuadraticGeodesicSourceSmoothTrace
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (_hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X} : Prop :=
  letI := R.toRiemannAtlas.toChartedSpace
  letI := R.toRiemannAtlas.isManifold
  ∀ hp : IsUniformization Γ p,
    let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
      (utm_liftQD_differentiableOn q.property hp)
    letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
    ∀ {a b : ℍ} (γ : Path a b), a ≠ b →
      phiLengthPath (qH : ℍ → ℂ → ℂ) γ < ⊤ →
      (∀ η : Path a b, phiLengthPath (qH : ℍ → ℂ → ℂ) γ ≤
        phiLengthPath (qH : ℍ → ℂ → ℂ) η) →
      ∃ δ : Path a b,
        HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface δ ∧
        NativePathHasNoPause δ ∧
        ∃ (σ : unitInterval → unitInterval) (hσ : Continuous σ)
          (hσ0 : σ 0 = 0) (hσ1 : σ 1 = 1),
          Monotone σ ∧ γ = δ.reparam σ hσ hσ0 hσ1

end LowDimensionalTopology.Unproved.Teichmuller
