module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticLeafChartPlaques
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UnitInterval

/-! Every actual transverse arc admits compact monotone natural-coordinate patches. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Surfaces.LocallySamePlaques
universe u
variable {X : Type u} [TopologicalSpace X]
  {e d n : OpenPartialHomeomorph X ℂ} {p : X}

theorem symm (h : LocallySamePlaques e d p) : LocallySamePlaques d e p := by
  obtain ⟨W, hWo, hpW, hsub, h⟩ := h
  exact ⟨W, hWo, hpW, fun x hx => ⟨(hsub hx).2, (hsub hx).1⟩,
    fun x hx y hy => (h x hx y hy).symm⟩

theorem trans (hed : LocallySamePlaques e d p) (hdn : LocallySamePlaques d n p) :
    LocallySamePlaques e n p := by
  obtain ⟨U, hUo, hpU, hUsub, hU⟩ := hed
  obtain ⟨V, hVo, hpV, hVsub, hV⟩ := hdn
  exact ⟨U ∩ V, hUo.inter hVo, ⟨hpU, hpV⟩,
    fun x hx => ⟨(hUsub hx.1).1, (hVsub hx.2).2⟩,
    fun x hx y hy => (hU x hx.1 y hy.1).trans (hV x hx.2 y hy.2)⟩

end LowDimensionalTopology.Geometry.Surfaces.LocallySamePlaques

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {q : HolomorphicQuadraticDifferential R.toRiemannAtlas}

/-- Natural charts of the same differential preserve transverse absolute differences locally. -/
theorem quadraticNaturalLeafCharts_abs_difference
    {e d : OpenPartialHomeomorph X ℂ} (he : IsQuadraticNaturalLeafChart R q e)
    (hd : IsQuadraticNaturalLeafChart R q d) {p : X} (hp : p ∈ e.source ∩ d.source) :
    ∃ W : Set X, IsOpen W ∧ p ∈ W ∧ W ⊆ e.source ∩ d.source ∧
      ∀ x ∈ W, ∀ y ∈ W,
        |(e y).im - (e x).im| = |(d y).im - (d x).im| := by
  let := R.toRiemannAtlas.toChartedSpace
  have hE := he.2 p hp.1
  have hD := hd.2 p hp.2
  obtain ⟨ε, c, hε, hEq⟩ := LiZhongQC.s26d_a_natural_unique
    (W := fun x => e x - e p) (W' := fun x => d x - d p)
    (he.1 hp.1) hE.1 hE.2.2.2 hD.1 hD.2.2.2
  have hN : (e.source ∩ d.source) ∩
      {x | e x - e p = ε * (d x - d p) + c} ∈ 𝓝 p :=
    inter_mem (inter_mem (e.open_source.mem_nhds hp.1) (d.open_source.mem_nhds hp.2)) hEq
  obtain ⟨W, hWS, hWo, hpW⟩ := mem_nhds_iff.mp hN
  refine ⟨W, hWo, hpW, fun x hx => (hWS hx).1, ?_⟩
  intro x hx y hy
  have hxEq := congrArg Complex.im (hWS hx).2
  have hyEq := congrArg Complex.im (hWS hy).2
  rcases hε with rfl | rfl
  · simp only [one_mul, Complex.sub_im, Complex.add_im] at hxEq hyEq
    have heq : (e y).im - (e x).im = (d y).im - (d x).im := by linarith
    rw [heq]
  · simp only [neg_one_mul, Complex.sub_im, Complex.add_im, Complex.neg_im] at hxEq hyEq
    have heq : (e y).im - (e x).im = -((d y).im - (d x).im) := by linarith
    rw [heq, abs_neg]

/-- One compact natural-coordinate patch of the unchanged arc parameter. -/
structure QuadraticTransverseCoordinatePatch (A : SingularFoliationAtlas R) (α : A.TransverseArc) where
  chart : OpenPartialHomeomorph X ℂ
  natural : IsQuadraticNaturalLeafChart R q chart
  left : unitInterval
  right : unitInterval
  left_le_right : left ≤ right
  source : ∀ t ∈ Icc left right, α.curve t ∈ chart.source
  monotone : StrictMonoOn (fun t => (chart (α.curve t)).im) (Icc left right) ∨
    StrictAntiOn (fun t => (chart (α.curve t)).im) (Icc left right)

theorem QuadraticTransverseCoordinatePatch.continuous {A : SingularFoliationAtlas R}
    {α : A.TransverseArc} (P : QuadraticTransverseCoordinatePatch (q := q) A α) :
    ContinuousOn (fun t => (P.chart (α.curve t)).im) (Icc P.left P.right) :=
  Complex.continuous_im.comp_continuousOn
    (P.chart.continuousOn.comp α.curve.continuous.continuousOn P.source)

/-- Every transverse parameter has a closed interval neighborhood with an actual
strictly monotone or antitone natural transverse coordinate. -/
theorem exists_quadraticTransverseCoordinatePatch {A : SingularFoliationAtlas R}
    (hA : IsHorizontalFoliationAtlasOf R q A) (α : A.TransverseArc) (t : unitInterval) :
    ∃ P : QuadraticTransverseCoordinatePatch (q := q) A α, Icc P.left P.right ∈ 𝓝 t := by
  let := R.toRiemannAtlas.toChartedSpace
  have hregular : LiZhongQC.IsRegularPoint (q : X → ℂ → ℂ) (α.curve t) := by
    have ht := α.regular t
    rw [hA.1] at ht
    simpa only [mem_ofPred_eq, not_not] using ht
  obtain ⟨e, he, J, hJo, htJ, hJsource, hJmono⟩ := α.crosses t
  obtain ⟨d, hd, n, hn, hDN⟩ := hA.2 (α.curve t) hregular
  have hpd : α.curve t ∈ d.source := by
    obtain ⟨W, _, hpW, hsub, _⟩ := hDN
    exact (hsub hpW).1
  have hEN := (A.compatible e he d hd (α.curve t) ⟨hJsource t htJ, hpd⟩).trans hDN
  obtain ⟨W, hWo, htW, hWsub, hW⟩ := hEN
  have hN : J ∩ α.curve ⁻¹' W ∈ 𝓝 t :=
    inter_mem (hJo.mem_nhds htJ) (α.curve.continuous.continuousAt.preimage_mem_nhds (hWo.mem_nhds htW))
  obtain ⟨a, b, htab, habN, habsub⟩ := exists_Icc_mem_subset_of_mem_nhds hN
  have hsource : ∀ s ∈ Icc a b, α.curve s ∈ n.source :=
    fun s hs => (hWsub (habsub hs).2).2
  have hcont : ContinuousOn (fun s => (n (α.curve s)).im) (Icc a b) :=
    Complex.continuous_im.comp_continuousOn (n.continuousOn.comp α.curve.continuous.continuousOn hsource)
  have hinj : (Icc a b).InjOn (fun s => (n (α.curve s)).im) := by
    intro s hs u hu hsu
    have heq : (e (α.curve s)).im = (e (α.curve u)).im :=
      (hW _ (habsub hs).2 _ (habsub hu).2).mpr hsu
    rcases hJmono with hm | hm
    · exact hm.injOn (habsub hs).1 (habsub hu).1 heq
    · exact hm.injOn (habsub hs).1 (habsub hu).1 heq
  exact ⟨⟨n, hn, a, b, htab.1.trans htab.2, hsource,
    hcont.strictMonoOn_of_injOn_Icc' (htab.1.trans htab.2) hinj⟩, habN⟩

end LowDimensionalTopology.Geometry.Teichmuller
