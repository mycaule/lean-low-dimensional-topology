module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLipschitzMinimum
public import LowDimensionalTopology.Geometry.Teichmuller.NativeNonpausingArcLengthParameter
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticFiniteTraceLength
public import LowDimensionalTopology.Geometry.Teichmuller.NativeFiniteQuadraticMinimum
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticAngleConsumers

/-!
# Non-pausing Lipschitz normalization of an actual finite minimum

The original minimum factors through a non-pausing Lipschitz path by a
continuous monotone clock. Weighted substitution preserves its actual
quadratic length and minimum. The existing finite bigon consumer then
compares the original traces of two supplied finite minima.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped ENNReal NNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- Under finite bigon extraction, two original finite minima have the
same range even when their original clocks have pauses. -/
theorem native_finite_minima_range_eq_of_bigonExtraction
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (α β : Path a b), a ≠ b →
        phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) α < ⊤ →
        phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) β < ⊤ →
        (∀ η : Path a b, phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) α ≤
          phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) η) →
        (∀ η : Path a b, phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) β ≤
          phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) η) →
        Set.range α = Set.range β := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b α β hab hαfinite hβfinite hαmin hβmin
  obtain ⟨A, _, _, _, _, _, hAgeo, hAtrace, _⟩ :=
    normalize_native_finite_minimum_lipschitz R q hq hp α hab hαfinite hαmin
  obtain ⟨B, _, _, _, _, _, hBgeo, hBtrace, _⟩ :=
    normalize_native_finite_minimum_lipschitz R q hq hp β hab hβfinite hβmin
  have he := native_quadratic_geodesic_range_eq_of_bigonExtraction R q hq
    hp A B hab hAgeo hBgeo
  exact hAtrace.symm.trans (he.trans hBtrace)

end LowDimensionalTopology.Geometry.Teichmuller
