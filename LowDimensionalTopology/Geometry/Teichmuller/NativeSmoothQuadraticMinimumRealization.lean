module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticSmoothCofinality
public import LowDimensionalTopology.Geometry.Teichmuller.NativeSmoothQuadraticLocalGlobal

/-!
# Actual all-path minimality of the original source-smooth minimum

The exact smooth-cofinality producer supplies the single approximation input
of the existing source-smooth global-minimum consumer. Its original surface,
genus, differential, uniformization and path-minimum contract are retained.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- An original source-smooth global minimum is a minimum among all actual
paths, with the smooth-cofinality input supplied by its exact producer. -/
theorem native_sourceSmooth_globalMinimizer_isAllPathMinimum_realized
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (g : ℕ) (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (L : Path a b),
        IsGlobalQuadraticMinimizer upperHalfNativeSurface qH L →
        ∀ δ : Path a b, phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) L ≤
          phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) δ := by
  exact native_sourceSmooth_globalMinimizer_isAllPathMinimum
    nativeQuadraticSmoothCofinality R g hg hgenus q hq

end LowDimensionalTopology.Geometry.Teichmuller
