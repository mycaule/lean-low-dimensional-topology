module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenBoundaryCircles
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenStabilizerFoldEquivariance
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.LocalIsometryClassification
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.GeodesicReflections

/-!
# True native complete-line germs of the original retained boundary

The doubled original chart axis identifies the literal retained boundary.
The actual subgroup projection is locally injective, so its fold square
locks the inverse image to the same original inclusion. Native covering and
chart local distances then give an actual GL germ, whose inverse axis is
the entire frontier in a genuine open neighbourhood. No full-axis or
geodesic-circle certificate is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)

theorem OriginalGeodesicBoundaryInput.doubleChart_axis_iff
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty) (x : BoundaryDouble S (U : Set S)ᶜ)
    (hx : x ∈ (input.doubleChart e he hne).source) :
    (input.doubleChart e he hne x).re = 0 ↔ boundaryDoubleBase x ∉ U := by
  induction x using Quotient.inductionOn with
  | h p =>
    rcases p with ⟨b, s⟩
    have hs : s ∈ e.source := by rw [input.doubleChart_source] at hx; exact hx
    have hz : (e s).val.re = 0 ↔ s ∉ U := by
      constructor
      · intro hzero hsu
        have hp := (input.interior_iff e he s hs).mp hsu
        linarith
      · intro hsu
        exact le_antisymm (le_of_not_gt (fun h => hsu ((input.interior_iff e he s hs).mpr h)))
          (e s).property
    rw [input.doubleChart_apply e he hne b s hs]
    cases b
    · change (UpperHalfPlane.J • (e s).val).re = 0 ↔ s ∉ U
      rw [originalHalfPlane_reflection_re, neg_eq_zero]
      exact hz
    · exact hz

theorem originalBoundaryDoubleFold_eq_self_of_boundary
    (x : BoundaryDouble S (U : Set S)ᶜ) (hx : boundaryDoubleBase x ∉ U) :
    originalBoundaryDoubleFold U x = x := by
  induction x using Quotient.inductionOn with
  | h p => exact Quotient.sound ⟨rfl, Or.inr hx⟩

theorem OriginalGeodesicBoundaryInput.stabilizerHalfPlane_frontier_preimage :
    frontier input.doubleOriginalLift =
      input.stabilizerModel.halfPlaneCover ⁻¹' (input.stabilizerInclusion '' (U : Set S)ᶜ) := by
  have hopen := input.stabilizerModel.halfPlaneCover_covering.isLocalHomeomorph.isOpenMap
  have h := hopen.preimage_frontier_eq_frontier_preimage
    input.stabilizerModel.halfPlaneCover_covering.continuous (s := range input.stabilizerInclusion)
  rw [input.stabilizerHalfPlane_preimage, input.stabilizerFrontier_eq_originalBoundary] at h
  exact h.symm

/-- Near a true lifted boundary point, actual projection injectivity identifies
the region frontier with the original doubled chart's actual axis. -/
theorem OriginalGeodesicBoundaryInput.stabilizerFrontier_axis_neighborhood
    (z : ℍ) (hz : z ∈ frontier input.doubleOriginalLift)
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty)
    (hze : input.doubleHalfPlaneCover z ∈ (input.doubleChart e he hne).source) :
    ∃ W : Set ℍ, IsOpen W ∧ z ∈ W ∧
      W ⊆ input.doubleHalfPlaneCover ⁻¹' (input.doubleChart e he hne).source ∧
      ∀ w ∈ W, w ∈ frontier input.doubleOriginalLift ↔
        (input.doubleChart e he hne (input.doubleHalfPlaneCover w)).re = 0 := by
  let N := input.stabilizerModel
  let T := input.stabilizerInclusion.comp input.stabilizerRetraction
  have hproj (w : ℍ) : input.stabilizerProjection (N.halfPlaneCover w) = input.doubleHalfPlaneCover w :=
    (input.stabilizerProjection_halfPlaneCover w).trans
      (congrFun input.doubleHyperbolicModel_halfPlaneCover w)
  have hzbd : N.halfPlaneCover z ∈ input.stabilizerInclusion '' (U : Set S)ᶜ := by
    rw [input.stabilizerHalfPlane_frontier_preimage] at hz
    exact hz
  obtain ⟨s, _hs, hsz⟩ := hzbd
  have hTz : T (N.halfPlaneCover z) = N.halfPlaneCover z := by
    rw [← hsz]
    exact congrArg input.stabilizerInclusion (input.stabilizerRetraction_inclusion s)
  obtain ⟨c, hzc, hc⟩ :=
    (pantsNielsenExtensionProjection_isLocalHomeomorph input.doubleHyperbolicModel
      (range (fun s : S =>
        (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (true, s) : BoundaryDouble S (U : Set S)ᶜ)))
      input.doubleOriginalDiscAnchor) (N.halfPlaneCover z)
  let D := c.source ∩ T ⁻¹' c.source
  have hDo : IsOpen D := c.open_source.inter (c.open_source.preimage T.continuous)
  have hzD : N.halfPlaneCover z ∈ D := ⟨hzc, show T (N.halfPlaneCover z) ∈ c.source from hTz.symm ▸ hzc⟩
  let W := N.halfPlaneCover ⁻¹' D ∩ input.doubleHalfPlaneCover ⁻¹' (input.doubleChart e he hne).source
  have hWo : IsOpen W := (hDo.preimage N.halfPlaneCover_covering.continuous).inter
    ((input.doubleChart e he hne).open_source.preimage input.doubleHalfPlaneCover_isCoveringMap.continuous)
  refine ⟨W, hWo, ⟨hzD, hze⟩, inter_subset_right, ?_⟩
  intro w hw
  constructor
  · intro hwfront
    have hwbd : N.halfPlaneCover w ∈ input.stabilizerInclusion '' (U : Set S)ᶜ := by
      rw [input.stabilizerHalfPlane_frontier_preimage] at hwfront
      exact hwfront
    obtain ⟨t, ht, htw⟩ := hwbd
    have hp : input.doubleHalfPlaneCover w =
        (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (true, t) : BoundaryDouble S (U : Set S)ᶜ) :=
      (hproj w).symm.trans
        ((congrArg input.stabilizerProjection htw.symm).trans (input.stabilizerInclusion_projection t))
    have hbase : boundaryDoubleBase (input.doubleHalfPlaneCover w) = t := congrArg boundaryDoubleBase hp
    exact (input.doubleChart_axis_iff e he hne _ hw.2).mpr (hbase.symm ▸ ht)
  · intro hwaxis
    have hsbd : boundaryDoubleBase (input.doubleHalfPlaneCover w) ∉ U :=
      (input.doubleChart_axis_iff e he hne _ hw.2).mp hwaxis
    have hfix := originalBoundaryDoubleFold_eq_self_of_boundary (input.doubleHalfPlaneCover w) hsbd
    have hFT (y : input.stabilizerSurface) : input.stabilizerProjection (T y) =
        originalBoundaryDoubleFold U (input.stabilizerProjection y) :=
      input.stabilizerInclusion_projection (input.stabilizerRetraction y)
    have hF : input.stabilizerProjection (T (N.halfPlaneCover w)) =
        input.stabilizerProjection (N.halfPlaneCover w) :=
      (hFT _).trans ((congrArg (originalBoundaryDoubleFold U) (hproj w)).trans
        (hfix.trans (hproj w).symm))
    have hTw : T (N.halfPlaneCover w) = N.halfPlaneCover w := by
      apply c.injOn hw.1.2 hw.1.1
      rw [← hc]
      exact hF
    have hI : input.stabilizerInclusion (boundaryDoubleBase (input.doubleHalfPlaneCover w)) =
        N.halfPlaneCover w :=
      (congrArg input.stabilizerInclusion (congrArg boundaryDoubleBase (hproj w)).symm).trans hTw
    rw [input.stabilizerHalfPlane_frontier_preimage]
    exact ⟨_, hsbd, hI⟩

/-- Every actual lifted boundary point has an open neighbourhood in which
the entire frontier is exactly one genuine native complete-line carrier. -/
theorem OriginalGeodesicBoundaryInput.stabilizerFrontier_native_line_germ
    (z : ℍ) (hz : z ∈ frontier input.doubleOriginalLift) :
    ∃ L : HalfPlaneLine, z ∈ L.carrier ∧ ∃ V : Set ℍ, IsOpen V ∧ z ∈ V ∧
      frontier input.doubleOriginalLift ∩ V = L.carrier ∩ V := by
  let := input.doubleMetric
  obtain ⟨e, he, hne, hze⟩ := input.doubleChart_cover (input.doubleHalfPlaneCover z)
  obtain ⟨W, hWo, hzW, _hWs, haxis⟩ := input.stabilizerFrontier_axis_neighborhood z hz e he hne hze
  obtain ⟨D, hDz, hpdist⟩ := input.doubleHalfPlaneCover_locally_isometric z
  obtain ⟨r, hr, hedist⟩ := input.doubleChart_locally_isometric e he hne _ hze
  have hnhds : (W ∩ D) ∩ input.doubleHalfPlaneCover ⁻¹'
      Metric.ball (input.doubleHalfPlaneCover z) r ∈ 𝓝 z :=
    inter_mem (inter_mem (hWo.mem_nhds hzW) hDz)
      (input.doubleHalfPlaneCover_isCoveringMap.continuous.continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds _ hr))
  obtain ⟨V, hVsub, hVo, hzV⟩ := mem_nhds_iff.mp hnhds
  obtain ⟨g, hg⟩ := Hyperbolic.exists_realGL_eqOn_of_dist_eq_on_open hVo ⟨z, hzV⟩
    (fun w => input.doubleChart e he hne (input.doubleHalfPlaneCover w)) (by
      intro u hu v hv
      exact (hedist _ (hVsub hu).2 _ (hVsub hv).2).trans
        (hpdist u (hVsub hu).1.2 v (hVsub hv).1.2))
  obtain ⟨L, hL, _hReflection⟩ := (HalfPlaneLine.vertical 0).reflection_conjugation_exists g⁻¹
  have hLine (w : ℍ) : w ∈ L.carrier ↔ (g • w).re = 0 := by
    rw [hL]
    constructor
    · rintro ⟨a, ha, he⟩
      rw [← he, smul_inv_smul]
      exact ha
    · intro hw
      exact ⟨g • w, hw, inv_smul_smul g w⟩
  have hiff (w : ℍ) (hw : w ∈ V) : w ∈ frontier input.doubleOriginalLift ↔ w ∈ L.carrier := by
    rw [haxis w (hVsub hw).1.1, ← hg w hw]
    exact (hLine w).symm
  refine ⟨L, (hiff z hzV).mp hz, V, hVo, hzV, ?_⟩
  ext w
  exact and_congr_left (fun hw => hiff w hw)

end LowDimensionalTopology.Geometry.Surfaces
