module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticSmoothCofinality
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticCommonArcConsumers
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticAngleConsumers

/-!
# Source-smooth geodesic consumers with their actual normalization

The original source-smooth normalization and smooth cofinality now supply
the two corresponding inputs of the chapter's existing consumers. The
original surface, differential, uniformization, path clocks and conclusions
are retained, as are every remaining explicit finite geometric input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC LowDimensionalTopology.Unproved.Teichmuller

/-- The original local/global equivalence with the normalization and
smooth-cofinality inputs supplied by their exact producers. -/
theorem native_sourceSmooth_isPhiGeodesic_iff_globalMinimizer_of_geometry
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (g : ℕ) (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X}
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
        (IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) L ↔
          IsGlobalQuadraticMinimizer upperHalfNativeSurface qH L ∧
            NativeQuadraticPathClock L) := by
  exact native_sourceSmooth_isPhiGeodesic_iff_globalMinimizer_of_normalization
    nativeQuadraticSmoothCofinality R g hg hgenus q hq
    (quadraticGeodesicSourceSmoothTrace R q hq (Γ := Γ) (p := p))
    hbigon hextract (quadraticGeodesicLocalAngleBound R q hq (Γ := Γ) (p := p))

/-- Distinct original lifted endpoints have a source-smooth minimum with
the unique native geodesic range under the remaining geometric inputs. -/
theorem native_sourceSmooth_lifted_geodesic_exists_unique_minimum_of_geometry
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (g : ℕ) (_hg : 2 ≤ g) (_hgenus : R.HasGenus g)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X}
    (hbigon : QuadraticGeodesicBigonExtraction R q hq (Γ := Γ) (p := p)) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ a b : UpperHalfPlane, a ≠ b → ∃ δ : Path a b,
        IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) δ ∧
        IsGlobalQuadraticMinimizer upperHalfNativeSurface qH δ ∧
        ∀ η : Path a b, IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) η →
          Set.range δ = Set.range η := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b hab
  obtain ⟨γ, hγfinite, hγmin⟩ :=
    exists_native_lifted_finite_minimum R q hq hp a b
  obtain ⟨δ, hδsmooth, hδgeo, hδmin, _htrace⟩ :=
    native_finite_minimum_smooth_normalization R q hq hp γ hab hγfinite hγmin
  have hδsmoothMin : IsGlobalQuadraticMinimizer upperHalfNativeSurface qH δ :=
    (isGlobalQuadraticMinimizer_iff_length_le upperHalfNativeSurface qH δ).mpr
      ⟨hδsmooth, fun η _hη => hδmin η⟩
  refine ⟨δ, hδgeo, hδsmoothMin, ?_⟩
  intro η hη
  exact native_quadratic_geodesic_range_eq_of_bigonExtraction
    R q hq hbigon hp δ η hab hδgeo hη

/-- The original smooth quadratic segment is the unique minimizing range
under the same remaining finite bigon and polygon extraction inputs. -/
theorem native_sourceSmooth_segment_uniqueGlobalMinimizer_of_extraction
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (g : ℕ) (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X}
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
  exact native_sourceSmooth_segment_uniqueGlobalMinimizer_of_normalization_and_extraction
    nativeQuadraticSmoothCofinality R g hg hgenus q hq
    (quadraticGeodesicSourceSmoothTrace R q hq (Γ := Γ) (p := p))
    hbigon hextract

end LowDimensionalTopology.Geometry.Teichmuller
