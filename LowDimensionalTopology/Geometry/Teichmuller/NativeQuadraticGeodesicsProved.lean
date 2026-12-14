/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticSmoothGeodesicConsumers
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticGeodesicPolygonConsumers
public import LowDimensionalTopology.Geometry.Teichmuller.NativeHorizontalLeafNoCycle
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticThetaArcUniqueness
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticBigonExtractionProof
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLoopExclusionProof
public import LowDimensionalTopology.Geometry.Teichmuller.NativeFiniteHorizontalCycleCarrierProof
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticZeroEndpointRay

/-! Lifted quadratic geodesics and actual horizontal cycles with all geometric inputs proved. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal

open LowDimensionalTopology.Unproved.Teichmuller

theorem native_sourceSmooth_lifted_geodesic_exists_unique_minimum_proved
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
      ∀ a b : UpperHalfPlane, a ≠ b → ∃ δ : Path a b,
        IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) δ ∧
        IsGlobalQuadraticMinimizer upperHalfNativeSurface qH δ ∧
        ∀ η : Path a b, IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) η →
          Set.range δ = Set.range η :=
  native_sourceSmooth_lifted_geodesic_exists_unique_minimum_of_geometry
    R g hg hgenus q hq
    (quadraticGeodesicBigonExtraction_proved R q hq (Γ := Γ) (p := p))

theorem native_sourceSmooth_segment_uniqueGlobalMinimizer_proved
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
        HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface L →
        IsQuadraticSegment upperHalfNativeSurface qH L.toContinuousMap →
        IsGlobalQuadraticMinimizer upperHalfNativeSurface qH L ∧
          ∀ δ : Path a b, IsGlobalQuadraticMinimizer upperHalfNativeSurface qH δ →
            Set.range δ = Set.range L :=
  native_sourceSmooth_segment_uniqueGlobalMinimizer_of_extraction
    R g hg hgenus q hq
    (quadraticGeodesicBigonExtraction_proved R q hq (Γ := Γ) (p := p))
    (quadraticGeodesicFinitePolygonExtraction_proved R q hq (Γ := Γ) (p := p))

theorem native_sourceSmooth_isPhiGeodesic_iff_globalMinimizer_proved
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
        HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface L →
        (IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) L ↔
          IsGlobalQuadraticMinimizer upperHalfNativeSurface qH L ∧
            NativeQuadraticPathClock L) :=
  native_sourceSmooth_isPhiGeodesic_iff_globalMinimizer_of_geometry
    R g hg hgenus q hq
    (quadraticGeodesicBigonExtraction_proved R q hq (Γ := Γ) (p := p))
    (quadraticGeodesicFinitePolygonExtraction_proved R q hq (Γ := Γ) (p := p))

theorem nativeQuadraticGeodesic_loop_constant_proved
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ (z : UpperHalfPlane) (δ : Path z z),
        IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) δ → ∀ u, δ u = z :=
  nativeQuadraticGeodesic_loop_constant_of_polygon_inputs
    R q hq
    (quadraticGeodesicFinitePolygonExtraction_proved R q hq (Γ := Γ) (p := p))
    (quadraticGeodesicLocalAngleBound R q hq (Γ := Γ) (p := p))

theorem native_horizontal_leaf_loop_false_proved
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ _hp : IsUniformization Γ p,
      ∀ {a : UpperHalfPlane} (C : Path a a),
        IsActualHorizontalLeafLoop (utm_liftQD (q : X → ℂ → ℂ) p) C → False :=
  native_horizontal_leaf_loop_false nativeQuadraticZeroEndpointRay
    R q hq
    (quadraticGeodesicFinitePolygonExtraction_proved R q hq (Γ := Γ) (p := p))
    (quadraticGeodesicLocalAngleBound R q hq (Γ := Γ) (p := p))
    (nativeFiniteHorizontalCycleCarrier_proved R q hq (Γ := Γ) (p := p))

theorem native_thetaArc_phase_eq_of_zero_endpoints_without_injective_proved
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (g : ℕ) (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ _hp : IsUniformization Γ p,
      let ψ : ℂ → ℂ := utm_liftQD (q : X → ℂ → ℂ) p
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (α β : Path a b) (θα θβ : ℝ),
        ψ (a : ℂ) = 0 → ψ (b : ℂ) = 0 →
        HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface α →
        HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface β →
        IsHorizontalArc (fun z => Complex.exp (-(θα : ℂ) * Complex.I) * ψ z)
          (fun u : ℝ => (α.extend u : ℂ)) 0 1 →
        IsHorizontalArc (fun z => Complex.exp (-(θβ : ℂ) * Complex.I) * ψ z)
          (fun u : ℝ => (β.extend u : ℂ)) 0 1 →
        Complex.exp ((θα : ℂ) * Complex.I) =
          Complex.exp ((θβ : ℂ) * Complex.I) :=
  native_thetaArc_phase_eq_of_zero_endpoints_without_injective
    R g hg hgenus q hq
    (quadraticGeodesicBigonExtraction_proved R q hq (Γ := Γ) (p := p))
    (quadraticGeodesicLocalAngleBound R q hq (Γ := Γ) (p := p))

theorem phiGeodesic_range_eq_of_homotopic_proved
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (g : ℕ) (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ _hp : IsUniformization Γ p,
      ∀ {a b : X} (α β : Path a b),
        IsNativeQuadraticLocalGeodesic (q : X → ℂ → ℂ) α →
        IsNativeQuadraticLocalGeodesic (q : X → ℂ → ℂ) β →
        α.Homotopic β → Set.range α = Set.range β :=
  phiGeodesic_range_eq_of_homotopic_of_polygon_inputs
    R g hg hgenus q hq
    (quadraticGeodesicBigonExtraction_proved R q hq (Γ := Γ) (p := p))
    (quadraticGeodesicFinitePolygonExtraction_proved R q hq (Γ := Γ) (p := p))
    (quadraticGeodesicLocalAngleBound R q hq (Γ := Γ) (p := p))


end LowDimensionalTopology.Geometry.Teichmuller
