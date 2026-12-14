/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutBoundaryLines
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.HyperbolicReflectionPencils
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.RiemannManifoldEquivalences
public import LowDimensionalTopology.External.LiZhongQC.Lemmas.RectangleRigidity

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped UpperHalfPlane Manifold ContDiff Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open LowDimensionalTopology.Geometry.Hyperbolic

/-- Morera removes a vertical seam from a continuous map into an actual
complex surface. Analyticity is only assumed away from that seam. -/
theorem halfPlane_mdifferentiableAt_of_off_axis
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (f : ℍ → Y) (hf : Continuous f) {U : Set ℍ} (hU : IsOpen U)
    (hoff : ∀ u ∈ U, u.re ≠ 0 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f u)
    (u : ℍ) (hu : u ∈ U) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f u := by
  let e := chartAt ℂ (f u)
  let V := U ∩ f ⁻¹' e.source
  have hV : IsOpen V := hU.inter (e.open_source.preimage hf)
  have huV : u ∈ V := ⟨hu, mem_chart_source ℂ (f u)⟩
  let W := ((↑) : ℍ → ℂ) '' V
  have hW : IsOpen W := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hV
  have huW : (u : ℂ) ∈ W := ⟨u, huV, rfl⟩
  have hw (z : ℂ) (hz : z ∈ W) : 0 < z.im ∧ UpperHalfPlane.ofComplex z ∈ V := by
    obtain ⟨v, hv, rfl⟩ := hz
    exact ⟨v.im_pos, (UpperHalfPlane.ofComplex_apply v).symm ▸ hv⟩
  let F : ℂ → ℂ := fun z => e (f (UpperHalfPlane.ofComplex z))
  have hFc : ContinuousOn F W := by
    intro z hz
    obtain ⟨hzp, hzV⟩ := hw z hz
    have hc : ContinuousAt (fun w => f (UpperHalfPlane.ofComplex w)) z :=
      hf.continuousAt.comp (UpperHalfPlane.mdifferentiableAt_ofComplex hzp).continuousAt
    exact ((e.continuousAt hzV.2).comp (f := fun w : ℂ => f (UpperHalfPlane.ofComplex w)) hc).continuousWithinAt
  have hFd : DifferentiableOn ℂ F W := by
    apply LiZhongQC.differentiableOn_of_continuousOn_of_differentiableAt_off_line
      hW hFc 0 Complex.I Complex.I_ne_zero
    intro z hz hzne
    obtain ⟨hzp, hzV⟩ := hw z hz
    have hzr : (UpperHalfPlane.ofComplex z).re ≠ 0 := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hzp]
      intro hz0
      change z.re = 0 at hz0
      apply hzne
      simp [Complex.div_I, hz0]
    have he : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e (f (UpperHalfPlane.ofComplex z)) :=
      mdifferentiableAt_atlas (chart_mem_atlas ℂ (f u)) hzV.2
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((he.comp _ (hoff _ hzV.1 hzr)).comp _ (UpperHalfPlane.mdifferentiableAt_ofComplex hzp))
  have hEF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ f) u :=
    UpperHalfPlane.mdifferentiableAt_iff.mpr (hFd.differentiableAt (hW.mem_nhds huW))
  have hei : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm (e (f u)) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ (f u))
      (e.map_source (mem_chart_source ℂ (f u)))
  have hcomp := hei.comp u hEF
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.preimage_mem_nhds
    (e.open_source.mem_nhds (mem_chart_source ℂ (f u)))] with v hv
  exact (e.left_inv hv).symm

/-- Positive determinant-one normalization reduces any actual complete
hyperbolic line to the vertical-seam Morera theorem. -/
theorem halfPlane_mdifferentiableAt_of_off_line
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (f : ℍ → Y) (hf : Continuous f) (l : HalfPlaneLine)
    {U : Set ℍ} (hU : IsOpen U)
    (hoff : ∀ u ∈ U, u ∉ l.carrier → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f u)
    (u : ℍ) (hu : u ∈ U) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f u := by
  obtain ⟨q, hq⟩ := l.exists_SL_normalizer
  let g := Matrix.SpecialLinearGroup.mapGL ℝ q
  have hg : 0 < g.det.val := by simp [g]
  have hgi : 0 < g⁻¹.det.val := by simpa using inv_pos.mpr hg
  let e := realGLActionHomeomorph g
  have heD : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := UpperHalfPlane.mdifferentiable_smul hg
  have heiD : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm := UpperHalfPlane.mdifferentiable_smul hgi
  have hline : e '' l.carrier = (HalfPlaneLine.vertical 0).carrier := by
    rw [← hq, HalfPlaneLine.realGLMap_carrier]
    rfl
  have hG := halfPlane_mdifferentiableAt_of_off_axis (f ∘ e.symm)
    (hf.comp e.symm.continuous) (e.isOpenMap U hU) (fun w hw hwr => by
      have hmem : e.symm w ∈ U := by
        obtain ⟨v, hv, rfl⟩ := hw
        simpa only [e.symm_apply_apply] using hv
      have hnot : e.symm w ∉ l.carrier := by
        intro h
        have hwline : w ∈ (HalfPlaneLine.vertical 0).carrier := by
          rw [← hline]
          exact ⟨e.symm w, h, e.apply_symm_apply w⟩
        exact hwr hwline
      exact (hoff _ hmem hnot).comp w (heiD w)) (e u) ⟨u, hu, rfl⟩
  simpa only [Function.comp_def, e.symm_apply_apply] using hG.comp u (heD u)

/-- A continuous map between the original surfaces is analytic globally
if it is analytic off finitely many pairwise disjoint actual simple closed
geodesics. The original hyperbolic cover and original atlases are retained. -/
theorem HyperbolicSurfaceModel.riemannAnalyticMap_of_off_geodesicCut
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} (M : HyperbolicSurfaceModel R) (S : RiemannSurface Y)
    (L : Set (Set X)) (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (f : X → Y) (hf : Continuous f)
    (hoff : let := R.toRiemannAtlas.toChartedSpace
      let := S.toRiemannAtlas.toChartedSpace
      ∀ x ∉ ⋃₀ L, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) :
    RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas f := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := S.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.isManifold
  have hp : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) M.halfPlaneCover := by
    obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
    exact hp.2.1
  have hfc : Continuous (f ∘ M.halfPlaneCover) := hf.comp M.halfPlaneCover_covering.continuous
  have hfd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f ∘ M.halfPlaneCover) := by
    intro u
    by_cases hu : M.halfPlaneCover u ∈ ⋃₀ L
    · obtain ⟨l, O, hO, huO, _hlO, hOl⟩ :=
        M.halfPlane_geodesicCut_isolated_line L hL hdis hgeo u hu
      apply halfPlane_mdifferentiableAt_of_off_line (f ∘ M.halfPlaneCover) hfc l hO
        (fun v hv hvl => ?_) u huO
      have hvcut : M.halfPlaneCover v ∉ ⋃₀ L := by
        intro hvL
        exact hvl (hOl ▸ And.intro hv hvL)
      exact (hoff _ hvcut).comp v (hp v)
    · exact (hoff _ hu).comp u (hp u)
  have ha := riemannAnalyticMap_of_contMDiff_ofManifold
    (LiZhongQC.k22u_mdifferentiable_contMDiff hfd)
  rw [RiemannAtlas.ofManifold_toChartedSpace S.toRiemannAtlas] at ha
  exact RiemannAnalyticMap.of_comp_surjective_localHomeomorph M.halfPlaneCover_analytic
    M.halfPlaneCover_covering.isLocalHomeomorph M.halfPlaneCover_surjective hf ha

end LowDimensionalTopology.Geometry.Surfaces
