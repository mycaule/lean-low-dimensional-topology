module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLocalAngleBound
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticEndpointConsumers

/-!
# Native uniqueness consumers of the local angle theorem

The proved angle bound is supplied to the existing consumers. Finite
extraction, normalization and smooth cofinality remain explicit, and all
paths retain their original native geodesic clock.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC LowDimensionalTopology.Unproved.Teichmuller

/-- Two native local geodesics have the same range under the remaining
finite bigon extraction input. -/
theorem native_quadratic_geodesic_range_eq_of_bigonExtraction
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X}
    (hbigon : QuadraticGeodesicBigonExtraction R q hq (Γ := Γ) (p := p)) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (α β : Path a b), a ≠ b →
        IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) α →
        IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) β →
        Set.range α = Set.range β := by
  exact native_quadratic_geodesic_range_eq_of_bigon_inputs R q hq hbigon
    (quadraticGeodesicLocalAngleBound R q hq)

/-- The original source-smooth segment is the unique minimizing range
under the remaining normalization, cofinality and extraction inputs. -/
theorem native_sourceSmooth_segment_uniqueGlobalMinimizer_of_normalization_and_extraction
    (happrox : NativeQuadraticSmoothCofinality)
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (g : ℕ) (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X}
    (hregular : QuadraticGeodesicSourceSmoothTrace R q hq (Γ := Γ) (p := p))
    (hbigon : QuadraticGeodesicBigonExtraction R q hq (Γ := Γ) (p := p))
    (hextract : QuadraticGeodesicFinitePolygonExtraction R q hq (Γ := Γ) (p := p)) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (L : Path a b),
        HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface L →
        IsQuadraticSegment upperHalfNativeSurface qH L.toContinuousMap →
        IsGlobalQuadraticMinimizer upperHalfNativeSurface qH L ∧
          ∀ δ : Path a b, IsGlobalQuadraticMinimizer upperHalfNativeSurface qH δ →
            Set.range δ = Set.range L := by
  exact native_sourceSmooth_segment_uniqueGlobalMinimizer_of_normalization_and_geometry
    happrox R g hg hgenus q hq hregular hbigon hextract
    (quadraticGeodesicLocalAngleBound R q hq)

end LowDimensionalTopology.Geometry.Teichmuller
