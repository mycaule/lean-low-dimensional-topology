/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.GeodesicCutAnalyticRemovability
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticLocalDescent
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AntianalyticMapTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalReflectedClosedSurface

/-! Actual antiholomorphic maps extend across a finite geodesic cut.
Conjugating only the target charts reduces this to the already proved
geodesic-cut Morera theorem. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Complex
open scoped ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Surfaces
open Teichmuller.GeneralQC

private def cutMirrorAtlas {Y : Type} [TopologicalSpace Y] (B : RiemannAtlas Y) : RiemannAtlas Y where
  charts := originalReflectedChart '' B.charts
  cover y := by
    obtain ⟨e, he, hy⟩ := B.cover y
    exact ⟨originalReflectedChart e, mem_image_of_mem _ he, hy⟩
  compatible := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨g, hg, rfl⟩
    have hd : DifferentiableOn ℂ ((originalReflectedChart e).symm.trans (originalReflectedChart g))
        ((originalReflectedChart e).symm.trans (originalReflectedChart g)).source := by
      intro z hz
      have hz' : conj z ∈ (e.symm.trans g).source := hz
      have hh := (B.compatible e he g hg (conj z) hz').differentiableAt.conj_conj
      apply DifferentiableAt.differentiableWithinAt
      simpa only [OpenPartialHomeomorph.coe_trans, Function.comp_def,
        originalReflectedChart_apply, originalReflectedChart_symm_apply, Complex.conj_conj] using hh
    exact hd.analyticOnNhd ((originalReflectedChart e).symm.trans (originalReflectedChart g)).open_source

private def cutMirrorSurface {Y : Type} [TopologicalSpace Y] (S : RiemannSurface Y) : RiemannSurface Y where
  toRiemannAtlas := cutMirrorAtlas S.toRiemannAtlas
  t2Space := S.t2Space
  connectedSpace := S.connectedSpace

private theorem antianalytic_iff_analytic_cutMirror
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : RiemannAtlas X) (B : RiemannAtlas Y) (f : X → Y) :
    RiemannAntianalyticMap A B f ↔ RiemannAnalyticMap A (cutMirrorAtlas B) f := by
  constructor
  · rintro ⟨hf, ha⟩
    refine ⟨hf, ?_⟩
    rintro e he _ ⟨g, hg, rfl⟩
    exact (ha e he g hg).analyticOnNhd
      (riemannChartMapDomain_isOpen e f (originalReflectedChart g) hf)
  · intro ha
    refine ⟨ha.1, ?_⟩
    intro e he g hg
    exact (ha.2 e he (originalReflectedChart g) (mem_image_of_mem _ hg)).differentiableOn

/-- A continuous map that is antiholomorphic on actual analytic local
covering sheets off finitely many disjoint simple geodesics is
antiholomorphic everywhere, in the unchanged original source and target
atlases. The local sheets need cover only the complement of the cut. -/
theorem HyperbolicSurfaceModel.riemannAntianalyticMap_of_off_geodesicCut_cover
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} (M : HyperbolicSurfaceModel R) (S : RiemannSurface Y)
    (L : Set (Set X)) (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (f : X → Y) (hf : Continuous f)
    {ι : Type} (Z : ι → Type) [∀ i, TopologicalSpace (Z i)]
    (A : ∀ i, RiemannAtlas (Z i)) (p : ∀ i, Z i → X)
    (hp : ∀ i, RiemannAnalyticMap (A i) R.toRiemannAtlas (p i))
    (hpl : ∀ i, IsLocalHomeomorph (p i))
    (hcover : ∀ x ∉ ⋃₀ L, ∃ i, ∃ z : Z i, p i z = x)
    (ha : ∀ i, RiemannAntianalyticMap (A i) S.toRiemannAtlas (f ∘ p i)) :
    RiemannAntianalyticMap R.toRiemannAtlas S.toRiemannAtlas f := by
  apply (antianalytic_iff_analytic_cutMirror R.toRiemannAtlas S.toRiemannAtlas f).mpr
  apply M.riemannAnalyticMap_of_off_geodesicCut (cutMirrorSurface S) L hL hdis hgeo f hf
  dsimp only
  let := R.toRiemannAtlas.toChartedSpace
  let := (cutMirrorAtlas S.toRiemannAtlas).toChartedSpace
  intro x hx
  obtain ⟨i, z, rfl⟩ := hcover x hx
  exact (hp i).mdifferentiableAt_of_comp_localHomeomorph (hpl i) hf
    ((antianalytic_iff_analytic_cutMirror (A i) S.toRiemannAtlas (f ∘ p i)).mp (ha i)) z

end LowDimensionalTopology.Geometry.Surfaces
