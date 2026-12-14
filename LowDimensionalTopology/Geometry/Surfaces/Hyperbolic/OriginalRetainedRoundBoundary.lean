/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCompletedPantsFiniteGeneration
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFinitePantsStabilizerCore
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCompactCuspCore
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalEmbeddedGeodesicNormalization
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalAnalyticGeodesicCircle
public import LowDimensionalTopology.Geometry.Surfaces.CuspFilledCompactRegion

/-! The actual metric carrier embeds into a compact analytic region with a finite family of round boundary charts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

open Fuchsian MeasureTheory
open LowDimensionalTopology.Unproved.Teichmuller

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)
  (P : OriginalFiniteCompletedPants input.toOriginalCompleteGeodesicBoundaryMetric)

/-- An analytic open embedding carries an analytic geodesic circle
coordinate to an analytic circle coordinate with the specified trace. -/
theorem exists_round_chart_in_extension {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {M : HyperbolicSurfaceModel R} {T : RiemannSurface Y}
    (j : X → Y) (hj : IsOpenEmbedding j)
    (ha : RiemannAnalyticMap R.toRiemannAtlas T.toRiemannAtlas j)
    (c : EssentialSimpleCircle X) (q : OriginalClosedGeodesic M)
    (hq : range q.curve = range c.val) :
    ∃ e : OpenPartialHomeomorph ℂ Y, Metric.sphere (0 : ℂ) 1 ⊆ e.source ∧
      e '' Metric.sphere (0 : ℂ) 1 = j '' range c.val ∧
      ∀ d ∈ T.charts, AnalyticOnNhd ℂ (e.trans d) (e.trans d).source := by
  obtain ⟨r, hr, heq⟩ := c.exists_single_traversal_geodesic_of_trace q hq
  obtain ⟨e, he, htrace, hec, _⟩ := r.exists_analytic_round_chart hr
  let := R.connectedSpace
  let J := hj.toOpenPartialHomeomorph j
  refine ⟨e.trans J, fun z hz => ⟨he hz, mem_univ _⟩, ?_, ?_⟩
  · rw [← heq, ← htrace, image_image]
    rfl
  · intro d hd z hz
    obtain ⟨b, hb, hzb⟩ := R.cover (e z)
    have hmem : b (e z) ∈ riemannChartMapDomain b j d := by
      refine ⟨b.map_source hzb, ?_⟩
      change j (b.symm (b (e z))) ∈ d.source
      rw [b.left_inv hzb]
      exact hz.2
    have han := (ha.2 b hb d hd _ hmem).comp (f := ⇑(e.trans b)) (hec b hb z ⟨hz.1.1, hzb⟩)
    apply han.congr
    filter_upwards [(e.trans b).open_source.mem_nhds (show z ∈ (e.trans b).source from
      ⟨hz.1.1, hzb⟩)] with w hw
    change d (j (b.symm (b (e w)))) = d (j (e w))
    rw [b.left_inv (show e w ∈ b.source from hw.2)]

include P in
/-- The old core, with precisely the finitely many parabolic ends restored,
has exactly the old retained boundary. Its interior still contains the given
interior analytically and its circles have genuine analytic annular charts. -/
theorem OriginalGeodesicBoundaryInput.exists_compact_retained_region_of_completedPants
    (hnegative : OriginalNegativeEulerBetti S)
    (hno : OriginalHasNoFunnelEnds input.toOriginalCompleteGeodesicBoundaryMetric) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (T : RiemannSurface Y)
      (K : Set Y) (i : S → Y), IsEmbedding i ∧
      RiemannAnalyticMap A T.toRiemannAtlas (i ∘ (Subtype.val : U → S)) ∧
      IsCompact K ∧ IsConnected K ∧ K ⊆ closure (interior K) ∧
      range i ⊆ K ∧ (K \ range i).Finite ∧ i '' (U : Set S)ᶜ = frontier K ∧
      ∃ (n : ℕ) (e : Fin n → OpenPartialHomeomorph ℂ Y),
        Pairwise (fun a b => Disjoint (e a '' Metric.sphere (0 : ℂ) 1)
          (e b '' Metric.sphere (0 : ℂ) 1)) ∧
        frontier K = ⋃ a, e a '' Metric.sphere (0 : ℂ) 1 ∧
        (∀ a, Metric.sphere (0 : ℂ) 1 ⊆ (e a).source) ∧
        ∀ a, ∀ d ∈ T.charts, AnalyticOnNhd ℂ ((e a).trans d) ((e a).trans d).source := by
  let s := input.boundary_nonempty.choose
  have hNE := input.stabilizerGroup_nonElementary_of_negative_betti hnegative
  have hfg := P.fundamentalGroup_fg hnegative s
  let E := input.stabilizerFundamentalGroupEquiv s
  let := Group.fg_of_surjective (f := E.toMonoidHom) E.surjective
  have hFG := (input.stabilizerModel.fundamentalGroup_fg_iff (input.stabilizerInclusion s)).mp
    inferInstance
  obtain ⟨Y, tY, T, j, hj, ha, hf, hk, hnew⟩ :=
    input.stabilizerModel.exists_compact_cusp_filled_core hNE hFG
  rw [← input.stabilizerInclusion_range_eq_core_of_completedPants P hNE s hfg hno] at hk hnew
  let := input.connected
  let B := range input.stabilizerInclusion
  let K := j '' B ∪ (range j)ᶜ
  let i := j ∘ input.stabilizerInclusion
  have hreg : B ⊆ closure (interior B) := by
    rw [show B = range input.stabilizerInclusion from rfl,
      input.interior_stabilizerInclusion_range, input.closure_stabilizerInteriorInclusion_range]
  obtain ⟨hconn, hregK, hfront⟩ := compact_region_fill_interior_points T j hj hf B
    (isConnected_range input.stabilizerInclusion.continuous) hreg hk hnew
  have hB : frontier B = input.stabilizerInclusion '' (U : Set S)ᶜ := by
    rw [frontier, input.isClosed_stabilizerInclusion_range.closure_eq,
      input.interior_stabilizerInclusion_range]
    change range input.stabilizerInclusion \
      range (input.stabilizerInclusion ∘ (Subtype.val : U → S)) = _
    rw [range_comp, Subtype.range_val, ← image_univ,
      ← image_sdiff input.stabilizerInclusion_isEmbedding.injective]
    exact congrArg (fun t : Set S => input.stabilizerInclusion '' t) (compl_eq_univ_sdiff (U : Set S)).symm
  refine ⟨Y, tY, T, K, i, hj.isEmbedding.comp input.stabilizerInclusion_isEmbedding,
    ha.comp input.stabilizerInteriorInclusion_analytic, hk, hconn, hregK, ?_, ?_, ?_, ?_⟩
  · rw [show i = _ from rfl, range_comp]
    exact subset_union_left
  · rw [show i = _ from rfl, range_comp]
    exact hf.subset (fun _ hx => hx.1.resolve_left hx.2)
  · rw [hfront, hB, image_image]
    rfl
  · obtain ⟨n, c, hd, hu, hg⟩ := input.exists_stabilizer_circles_of_completedPants P
    rw [input.stabilizerRegion_frontier_image] at hu
    choose e hs he hec using fun a => (hg.2 (c a) (mem_range_self a)).elim
      (fun q hq => exists_round_chart_in_extension j hj ha (c a) q hq)
    refine ⟨n, e, ?_, ?_, hs, hec⟩
    · intro a b hab
      rw [he, he]
      exact disjoint_image_of_injective hj.injective (hd hab)
    · rw [hfront, hB, hu, image_iUnion]
      exact iUnion_congr fun a => (he a).symm


end LowDimensionalTopology.Geometry.Surfaces
