/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPositiveSphereEmbedding
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticCoverLocalOrientation
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.RiemannStandardModels
/-! Cancel the original finite-point inclusion in an actual positive
sphere-embedding chart square. The topological chart itself need not be
analytic; the canonical local homology generators are retained exactly. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped OnePoint
namespace LowDimensionalTopology.Geometry.Surfaces
open TauCeti

set_option backward.isDefEq.respectTransparency false in
/-- An actual analytic open embedding transports the canonical original
complex local homology generators, on the whole unchanged source. -/
theorem analyticOpenEmbedding_localOrientation_complex
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : RiemannSurface X) (S : RiemannSurface Y) (f : X → Y)
    (ha : RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas f)
    (hf : IsOpenEmbedding f) (x : X) :
    let := R.t2Space
    let := S.t2Space
    let := R.toRiemannAtlas.toChartedSpace
    let := S.toRiemannAtlas.toChartedSpace
    hf.localOrientationEquiv x 2 (R.complexHomologicalOrientation x) =
      S.complexHomologicalOrientation (f x) := by
  let := R.t2Space
  let := S.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  let u : (univ : Set X) := ⟨x, mem_univ x⟩
  have hi := (isOpen_univ : IsOpen (univ : Set X)).isOpenEmbedding_subtypeVal
  have hj : IsOpenEmbedding (fun z : (univ : Set X) => f z.val) := hf.comp hi
  have hh := analyticLocalHomeomorph_restrict_localOrientation R S ha hf.isLocalHomeomorph
    isOpen_univ hj u
  change (hf.comp hi).localOrientationEquiv u 2
    ((hi.localOrientationEquiv u 2).symm (R.complexHomologicalOrientation x)) =
      S.complexHomologicalOrientation (f x) at hh
  rw [← IsOpenEmbedding.localOrientationEquiv_trans hi hf] at hh
  change hf.localOrientationEquiv x 2
    (hi.localOrientationEquiv u 2 ((hi.localOrientationEquiv u 2).symm
      (R.complexHomologicalOrientation x))) = _ at hh
  simpa only [Equiv.apply_symm_apply] using hh

/-- The actual finite-point inclusion is analytic for the original plane
and sphere atlases, using their literal identity finite coordinate square. -/
theorem sphereFiniteInclusion_analytic :
    RiemannAnalyticMap complexPlaneRiemannSurface.toRiemannAtlas sphereRiemannAtlas
      (fun z : ℂ => (z : OnePoint ℂ)) := by
  apply (riemannAnalyticMap_iff_locally _ _ _).mpr
  refine ⟨OnePoint.continuous_coe, fun z => ?_⟩
  refine ⟨OpenPartialHomeomorph.refl ℂ, ?_, mem_univ _, sphereFiniteChart, ?_, ?_, ?_⟩
  · rfl
  · exact mem_insert _ _
  · rw [sphereFiniteChart_source]
    exact OnePoint.coe_ne_infty z
  · have he : riemannChartMap (OpenPartialHomeomorph.refl ℂ)
        (fun w : ℂ => (w : OnePoint ℂ)) sphereFiniteChart = id := by
      funext w
      exact sphereFiniteChart_coe w
    rw [he]
    exact analyticAt_id

set_option backward.isDefEq.respectTransparency false in
/-- A topological finite chart whose actual sphere square agrees with a
positive open sphere embedding transports the original local orientation
to the canonical complex-plane generator. No analyticity of the chart is
assumed. -/
theorem positiveSphereEmbedding_chart_localOrientation
    {X : Type} [TopologicalSpace X] (R : RiemannSurface X)
    (G : X → OnePoint ℂ) (hG : IsOpenEmbedding G)
    (hpos : let := R.t2Space
      let := R.toRiemannAtlas.toChartedSpace
      let := sphereRiemannSurface.toRiemannAtlas.toChartedSpace
      sphereRiemannSurface.complexHomologicalOrientation.comap hG = R.complexHomologicalOrientation)
    (Φ : OpenPartialHomeomorph X ℂ)
    (hsquare : ∀ x ∈ Φ.source, (Φ x : OnePoint ℂ) = G x) (x : Φ.source) :
    let := R.t2Space
    let := R.toRiemannAtlas.toChartedSpace
    let := complexPlaneRiemannSurface.toRiemannAtlas.toChartedSpace
    Φ.isOpenEmbedding_restrict.localOrientationEquiv x 2
      ((Φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv x 2).symm
        (R.complexHomologicalOrientation x.val)) =
      complexPlaneRiemannSurface.complexHomologicalOrientation (Φ x.val) := by
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  let := complexPlaneRiemannSurface.toRiemannAtlas.toChartedSpace
  let := sphereRiemannSurface.toRiemannAtlas.toChartedSpace
  let i : Φ.source → X := Subtype.val
  have hi : IsOpenEmbedding i := Φ.open_source.isOpenEmbedding_subtypeVal
  let f : Φ.source → ℂ := fun z => Φ z.val
  have hf : IsOpenEmbedding f := Φ.isOpenEmbedding_restrict
  have hI : IsOpenEmbedding (fun z : ℂ => (z : OnePoint ℂ)) := OnePoint.isOpenEmbedding_coe
  let ω := (hi.localOrientationEquiv x 2).symm (R.complexHomologicalOrientation x.val)
  have hglobal (y : X) : hG.localOrientationEquiv y 2 (R.complexHomologicalOrientation y) =
      sphereRiemannSurface.complexHomologicalOrientation (G y) := by
    have hh := HomologicalOrientation.localOrientationEquiv_comap_apply
      sphereRiemannSurface.complexHomologicalOrientation hG y
    rwa [hpos] at hh
  have hgeneric (q : Φ.source → OnePoint ℂ) (hq : IsOpenEmbedding q) (he : q = G ∘ i) :
      hq.localOrientationEquiv x 2 ω = sphereRiemannSurface.complexHomologicalOrientation (q x) := by
    subst q
    rw [← IsOpenEmbedding.localOrientationEquiv_trans hi hG]
    change hG.localOrientationEquiv x.val 2
      (hi.localOrientationEquiv x 2 ω) = sphereRiemannSurface.complexHomologicalOrientation (G x.val)
    simp only [ω, Equiv.apply_symm_apply]
    exact hglobal x.val
  have hboth := hgeneric _ (hI.comp hf) (funext fun z => hsquare z.val z.property)
  have hplane := analyticOpenEmbedding_localOrientation_complex complexPlaneRiemannSurface
    sphereRiemannSurface (fun z : ℂ => (z : OnePoint ℂ)) sphereFiniteInclusion_analytic hI (Φ x.val)
  change hf.localOrientationEquiv x 2 ω =
    complexPlaneRiemannSurface.complexHomologicalOrientation (f x)
  apply (hI.localOrientationEquiv (f x) 2).injective
  change ((hf.localOrientationEquiv x 2).trans (hI.localOrientationEquiv (f x) 2)) ω = _
  rw [IsOpenEmbedding.localOrientationEquiv_trans]
  exact hboth.trans hplane.symm

end LowDimensionalTopology.Geometry.Surfaces
