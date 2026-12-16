module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticGeodesicSubpath
import all LowDimensionalTopology.Geometry.Teichmuller.QuadraticGeodesicSubpath

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticSmoothCofinality
public import LowDimensionalTopology.Geometry.Teichmuller.NativePathIntervalFibers
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticMinimumNormalization
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLocalGeodesic
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLiftedFiniteMinimum
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticFiniteTraceLength
public import LowDimensionalTopology.Geometry.Teichmuller.NativeLiftedQuadraticIntervalLength
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticGlobalMinimizer
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticProjectionDistance
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticGeodesicPolygonConsumers
public import Mathlib.Topology.Subpath

/-!
# The actual smooth quadratic path carrier and local geodesics

The same native lifted differential is used for both path infima. The length
comparison takes arc factorization and smooth approximation as explicit
arguments and uses the original two path functions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal ContDiff Manifold

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

/-- The actual same-trace smooth curves have equal lengths, using the
explicit common-arc input and their own absolutely continuous parametrizations. -/
theorem native_sameTrace_length_eq_of_common_arc
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (_hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (α β : Path a b), a ≠ b →
        HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface α →
        HasPiecewiseSmoothChartSubdivision upperHalfNativeSurface β →
        NativePathHasIntervalFibers α → NativePathHasIntervalFibers β →
        Set.range α = Set.range β →
        phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) α =
          phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) β := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b α β hab hαSmooth hβSmooth hαFib hβFib htrace
  exact native_finite_sameTrace_length_eq_of_common_arc R q hp α β hab
    (quadraticLengthPath_lt_top_of_piecewiseSmooth upperHalfNativeSurface qH α hαSmooth)
    (quadraticLengthPath_lt_top_of_piecewiseSmooth upperHalfNativeSurface qH β hβSmooth)
    hαFib hβFib htrace

private theorem isNativeQuadraticLocalGeodesic_subpath_of_lt
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] (q : S → ℂ → ℂ)
    {a b : S} (γ : Path a b) (hγ : IsNativeQuadraticLocalGeodesic q γ)
    (s t : unitInterval) (hst : s < t) :
    IsNativeQuadraticLocalGeodesic q (γ.subpath s t) :=
  ⟨isPhiGeodesic_subpath_of_lt q γ hγ.1 s t hst, hγ.2.subpath s t hst⟩

private theorem native_geodesic_hasIntervalFibers
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
        (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (L : Path a b),
        IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) L → NativePathHasIntervalFibers L := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b L hgeo s t hst heq u hu
  rcases lt_or_eq_of_le hst with hlt | rfl
  · have hδ := isNativeQuadraticLocalGeodesic_subpath_of_lt (qH : UpperHalfPlane → ℂ → ℂ) L hgeo s t hlt
    let δLoop : Path (L s) (L s) := (L.subpath s t).cast rfl heq
    have hloopGeo : IsNativeQuadraticLocalGeodesic (qH : UpperHalfPlane → ℂ → ℂ) δLoop :=
      hδ.cast rfl heq
    have hconst := nativeQuadraticGeodesic_loop_constant_of_polygon_inputs
      R q hq hp (L s) δLoop hloopGeo
    have hmem : L u ∈ Set.range (L.subpath s t) := by
      rw [Path.range_subpath_of_le L s t hlt.le]
      exact ⟨u, hu, rfl⟩
    obtain ⟨v, hv⟩ := hmem
    have hvconst : (L.subpath s t) v = L s := hconst v
    exact hv.symm.trans hvconst
  · have hus : u = s := le_antisymm hu.2 hu.1
    rw [hus]

/-- Smooth cofinality converts the actual smooth minimum to a minimum among
all original paths; arbitrary paused clocks remain allowed here. -/
theorem native_sourceSmooth_globalMinimizer_isAllPathMinimum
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
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b L hmin
  have hdist : piecewiseSmoothQuadraticDistance upperHalfNativeSurface qH a b =
      phiDistRS (qH : UpperHalfPlane → ℂ → ℂ) a b := by
    apply le_antisymm
    · change piecewiseSmoothQuadraticDistance upperHalfNativeSurface qH a b ≤
        ⨅ δ : Path a b, phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) δ
      refine le_iInf fun δ => ENNReal.le_of_forall_pos_le_add fun ε hε hδfin => ?_
      obtain ⟨η, hηSmooth, hη⟩ :=
        nativeQuadraticSmoothCofinality R g hg hgenus q hq (Γ := Γ) (p := p) hp δ hδfin ε hε
      exact (piecewiseSmoothQuadraticDistance_le_length upperHalfNativeSurface qH η hηSmooth).trans hη
    · exact phiDistRS_le_piecewiseSmoothQuadraticDistance upperHalfNativeSurface qH a b
  have hall : ∀ δ : Path a b,
      phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) L ≤
        phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) δ := by
    intro δ
    rw [hmin.2, hdist]
    exact iInf_le (fun η : Path a b => phiLengthPath (qH : UpperHalfPlane → ℂ → ℂ) η) δ
  exact hall

/-- On the source-smooth carrier, native local geodesicity is equivalent to
the actual global minimum together with its explicit clock condition. -/
theorem native_sourceSmooth_isPhiGeodesic_iff_globalMinimizer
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
            NativeQuadraticPathClock L) := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b L hSmooth
  constructor
  · intro hgeo
    refine ⟨?_, hgeo.2⟩
    by_cases hab : a = b
    · subst b
      have hconst := nativeQuadraticGeodesic_loop_constant_of_polygon_inputs
        R q hq hp a L hgeo
      have hL : L = Path.refl a := by
        apply Path.ext
        funext u
        exact hconst u
      rw [hL]
      exact isGlobalQuadraticMinimizer_refl upperHalfNativeSurface qH a
    · obtain ⟨γ, hγFinite, hγMin⟩ :=
        exists_native_lifted_finite_minimum R q hq hp a b
      obtain ⟨κ, hκSmooth, hκGeo, hκMin, _hκTrace⟩ :=
        normalize_native_finite_minimum R q hq hp γ hab hγFinite hγMin
      have hκFinite := quadraticLengthPath_lt_top_of_piecewiseSmooth
        upperHalfNativeSurface qH κ hκSmooth
      have htrace : Set.range L = Set.range κ :=
        native_quadratic_geodesic_range_eq_of_bigon_inputs
          R q hq hp L κ hab hgeo hκGeo
      have hLFib := native_geodesic_hasIntervalFibers R q hq hp L hgeo
      have hκFib := native_geodesic_hasIntervalFibers R q hq hp κ hκGeo
      have hlen := native_finite_sameTrace_length_eq_of_common_arc R q hp
        L κ hab (quadraticLengthPath_lt_top_of_piecewiseSmooth
          upperHalfNativeSurface qH L hSmooth) hκFinite hLFib hκFib htrace
      apply (isGlobalQuadraticMinimizer_iff_length_le upperHalfNativeSurface qH L).mpr
      refine ⟨hSmooth, fun δ _hδ => ?_⟩
      rw [hlen]
      exact hκMin δ
  · rintro ⟨hmin, hclock⟩
    have hfinite := quadraticLengthPath_lt_top_of_piecewiseSmooth
      upperHalfNativeSurface qH L hSmooth
    have hall := native_sourceSmooth_globalMinimizer_isAllPathMinimum
      R g hg hgenus q hq hp L hmin
    exact ⟨native_finite_allPathMinimum_isPhiGeodesic R q hq hp L hfinite hall, hclock⟩

/-- The actual finite geodesic trace has a source-smooth shortest representative
with the unique local-geodesic range, using only its precise trace regularity. -/
theorem native_sourceSmooth_lifted_geodesic_exists_unique_minimum
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (g : ℕ) (_hg : 2 ≤ g) (_hgenus : R.HasGenus g)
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
          Set.range δ = Set.range η := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let qH := upperHalfNativeQuadratic (utm_liftQD (q : X → ℂ → ℂ) p)
    (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  dsimp only
  intro a b hab
  obtain ⟨γ, hγFinite, hγMin⟩ :=
    exists_native_lifted_finite_minimum R q hq hp a b
  obtain ⟨δ, hδSmooth, hδGeo, hδMin, _htrace⟩ :=
    normalize_native_finite_minimum R q hq hp γ hab hγFinite hγMin
  have hδSmoothMin : IsGlobalQuadraticMinimizer upperHalfNativeSurface qH δ :=
    (isGlobalQuadraticMinimizer_iff_length_le upperHalfNativeSurface qH δ).mpr
      ⟨hδSmooth, fun η _hη => hδMin η⟩
  refine ⟨δ, hδGeo, hδSmoothMin, ?_⟩
  intro η hη
  exact native_quadratic_geodesic_range_eq_of_bigon_inputs
    R q hq hp δ η hab hδGeo hη

end LowDimensionalTopology.Geometry.Teichmuller
