module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticSourceSmoothTrace
public import LowDimensionalTopology.Geometry.Teichmuller.NativePathIntervalFibers
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLocalGeodesic
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticFiniteTraceLength
public import LowDimensionalTopology.Geometry.Teichmuller.NativeFiniteQuadraticMinimum

/-!
# Length and local geodesicity of a normalized finite minimum

The theorem `quadraticGeodesicSourceSmoothTrace` supplies a new clock and its
monotone factorization. The existing weighted substitution theorem proves
equality of the two original lengths, and hence the new path's minimum and
corrected native local geodesicity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped ENNReal NNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- The normalized representative keeps the original trace and is an actual
minimum with a non-pausing native geodesic clock. -/
theorem normalize_native_finite_minimum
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
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b γ hab hfinite hmin
  obtain ⟨δ, hSmooth, hNoPause, σ, hσ, hσ0, hσ1, hσmono, hEq⟩ :=
    (quadraticGeodesicSourceSmoothTrace R q hq (Γ := Γ) (p := p)) hp γ hab hfinite hmin
  have hδfinite := quadraticLengthPath_lt_top_of_piecewiseSmooth
    upperHalfNativeSurface qH δ hSmooth
  have hlength := native_length_eq_reparam_of_lipschitz R q hp γ δ σ hσ hσ0 hσ1
    hσmono hEq
    (nativeH_lipschitz_of_length_lt_top (qH : UpperHalfPlane → ℂ → ℂ) γ hfinite)
    (nativeH_lipschitz_of_length_lt_top (qH : UpperHalfPlane → ℂ → ℂ) δ hδfinite)
  have hδmin (η : Path a b) :
      phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) δ ≤
        phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) η :=
    hlength.symm.trans_le (hmin η)
  refine ⟨δ, hSmooth,
    ⟨native_finite_allPathMinimum_isPhiGeodesic R q hq hp δ hδfinite hδmin,
      Or.inr hNoPause⟩, hδmin, ?_⟩
  rw [hEq, Path.range_reparam]

end LowDimensionalTopology.Geometry.Teichmuller
