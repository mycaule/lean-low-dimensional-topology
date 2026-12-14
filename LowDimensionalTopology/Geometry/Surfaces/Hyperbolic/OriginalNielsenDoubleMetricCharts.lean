module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenDoubleTransitions
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.AxisGluingDistance

/-!
# The actual double charts preserve the constructed complete metric locally

The genuine axis crossing realizes cross-sheet distance in the closed
half-plane metric gluing. Folding the original metric double never increases
distance. Near an original boundary point, a ball of radius min(R, eps)/8
keeps the minimizing axis route inside the supplied chart target, while
every route through boundary outside the chart costs more. Thus the actual
unfolded charts preserve the given double metric on small balls, including
seam balls. The complete local hyperbolic structure is constructed here;
a global developing/uniformizing covering remains a separate obligation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces

section FoldDistance

variable {X : Type*} [MetricSpace X] [CompleteSpace X] (B : Set X) [Nonempty B]

omit [CompleteSpace X] in
theorem metricBoundaryDouble_cross_dist_lower (x y : X) :
    dist x y ≤ dist (metricBoundaryDoubleLeft B x) (metricBoundaryDoubleRight B y) := by
  change dist x y ≤ (⨅ b : B, dist x b.val + dist y b.val) + 0
  rw [add_zero]
  apply le_ciInf
  intro b
  simpa only [dist_comm y b.val] using dist_triangle x b.val y

/-- Folding the genuine metric double back to the original space never increases distance. -/
theorem boundaryDoubleBase_dist_le (hB : IsClosed B) :
    letI := boundaryDoubleMetric B hB
    ∀ x y : BoundaryDouble X B, dist (boundaryDoubleBase x) (boundaryDoubleBase y) ≤ dist x y := by
  let := boundaryDoubleMetric B hB
  intro x y
  induction x using Quotient.inductionOn with
  | h p =>
    induction y using Quotient.inductionOn with
    | h q =>
      rcases p with ⟨b, x⟩
      rcases q with ⟨c, y⟩
      change dist x y ≤ dist (metricBoundaryDoubleMap B (b, x)) (metricBoundaryDoubleMap B (c, y))
      cases b <;> cases c
      · exact le_rfl
      · calc
          dist x y = dist y x := dist_comm _ _
          _ ≤ dist (metricBoundaryDoubleLeft B y) (metricBoundaryDoubleRight B x) :=
            metricBoundaryDouble_cross_dist_lower B y x
          _ = dist (metricBoundaryDoubleRight B x) (metricBoundaryDoubleLeft B y) := dist_comm _ _
      · exact metricBoundaryDouble_cross_dist_lower B x y
      · exact le_rfl

end FoldDistance

instance originalBorderedHalfPlane_completeSpace : CompleteSpace originalBorderedHalfPlane :=
  (isClosed_le continuous_const UpperHalfPlane.continuous_re).isComplete.completeSpace_coe

instance originalHalfPlaneBoundary_nonempty : Nonempty originalHalfPlaneBoundary :=
  ⟨⟨⟨UpperHalfPlane.I, by simp⟩, by simp [originalHalfPlaneBoundary]⟩⟩

theorem originalHalfPlaneBoundary_isClosed : IsClosed originalHalfPlaneBoundary :=
  isClosed_eq (UpperHalfPlane.continuous_re.comp continuous_subtype_val) continuous_const

/-- The full original geodesic half-plane double has its genuine metric gluing metric. -/
@[instance_reducible]
def originalHalfPlaneDoubleMetric :
    MetricSpace (BoundaryDouble originalBorderedHalfPlane originalHalfPlaneBoundary) :=
  boundaryDoubleMetric originalHalfPlaneBoundary originalHalfPlaneBoundary_isClosed

theorem originalHalfPlane_cross_glue_distance (x y : originalBorderedHalfPlane) :
    dist (metricBoundaryDoubleLeft originalHalfPlaneBoundary x)
      (metricBoundaryDoubleRight originalHalfPlaneBoundary y) =
      dist x.val (UpperHalfPlane.J • y.val) := by
  change (⨅ b : originalHalfPlaneBoundary, dist x.val b.val.val + dist y.val b.val.val) + 0 = _
  rw [add_zero]
  apply le_antisymm
  · obtain ⟨c, hc, hd⟩ := Hyperbolic.exists_axis_point_dist_eq_reflected x.val y.val x.property y.property
    let b : originalHalfPlaneBoundary := ⟨⟨c, by rw [hc]⟩, hc⟩
    rw [hd]
    exact ciInf_le ⟨0, forall_mem_range.mpr (fun _ => add_nonneg dist_nonneg dist_nonneg)⟩ b
  · apply le_ciInf
    intro b
    exact Hyperbolic.reflected_dist_le_axis_route x.val y.val b.val.val b.property

/-- The same literal boundary-double homeomorphism preserves the full hyperbolic distance,
including cross-sheet distances. -/
theorem originalHalfPlaneDoubleHomeomorph_isometry :
    letI := originalHalfPlaneDoubleMetric
    Isometry (α := BoundaryDouble originalBorderedHalfPlane originalHalfPlaneBoundary)
      originalHalfPlaneDoubleHomeomorph := by
  let := originalHalfPlaneDoubleMetric
  apply Isometry.of_dist_eq
  intro x y
  induction x using Quotient.inductionOn with
  | h p =>
    induction y using Quotient.inductionOn with
    | h q =>
      rcases p with ⟨b, x⟩
      rcases q with ⟨c, y⟩
      change dist (originalHalfPlaneDoubleMap (b, x)) (originalHalfPlaneDoubleMap (c, y)) =
        dist (metricBoundaryDoubleMap originalHalfPlaneBoundary (b, x))
          (metricBoundaryDoubleMap originalHalfPlaneBoundary (c, y))
      cases b <;> cases c
      · exact (Hyperbolic.realGL_isometry UpperHalfPlane.J).dist_eq x.val y.val
      · calc
          dist (UpperHalfPlane.J • x.val) y.val = dist y.val (UpperHalfPlane.J • x.val) := dist_comm _ _
          _ = dist (metricBoundaryDoubleLeft originalHalfPlaneBoundary y)
              (metricBoundaryDoubleRight originalHalfPlaneBoundary x) :=
            (originalHalfPlane_cross_glue_distance y x).symm
          _ = dist (metricBoundaryDoubleRight originalHalfPlaneBoundary x)
              (metricBoundaryDoubleLeft originalHalfPlaneBoundary y) := dist_comm _ _
      · exact (originalHalfPlane_cross_glue_distance x y).symm
      · rfl



variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)

theorem OriginalGeodesicBoundaryInput.doubleBase_dist_le :
    letI := input.metric.replaceTopology input.topology_eq
    letI := input.doubleMetric
    ∀ x y : BoundaryDouble S (U : Set S)ᶜ,
      dist (boundaryDoubleBase x) (boundaryDoubleBase y) ≤ dist x y := by
  let := input.metric.replaceTopology input.topology_eq
  let : CompleteSpace S := by
    change @CompleteSpace S (input.metric.replaceTopology input.topology_eq).toUniformSpace
    exact (congrArg (fun m : MetricSpace S => @CompleteSpace S m.toUniformSpace)
      (MetricSpace.replaceTopology_eq input.metric input.topology_eq)).mpr input.complete
  let : Nonempty {s : S // s ∉ U} := input.boundary_nonempty.to_subtype
  exact boundaryDoubleBase_dist_le (U : Set S)ᶜ U.isOpen.isClosed_compl

theorem OriginalGeodesicBoundaryInput.doubleMetric_cross_dist (s t : S) :
    letI := input.metric.replaceTopology input.topology_eq
    letI := input.doubleMetric
    dist (α := BoundaryDouble S (U : Set S)ᶜ)
      (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (true, s) : BoundaryDouble S (U : Set S)ᶜ)
      (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (false, t) : BoundaryDouble S (U : Set S)ᶜ) =
      ⨅ b : {b : S // b ∉ U}, dist s b.val + dist t b.val := by
  let := input.metric.replaceTopology input.topology_eq
  let := input.doubleMetric
  change (⨅ b : {b : S // b ∉ U}, dist s b.val + dist t b.val) + 0 = _
  exact add_zero _

theorem OriginalGeodesicBoundaryInput.doubleChart_locally_isometric_of_interior
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty) (a : BoundaryDouble S (U : Set S)ᶜ)
    (ha : a ∈ (input.doubleChart e he hne).source) (haU : boundaryDoubleBase a ∈ U) :
    letI := input.doubleMetric
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball a r, ∀ y ∈ Metric.ball a r,
      dist (input.doubleChart e he hne x) (input.doubleChart e he hne y) = dist x y := by
  let := input.metric.replaceTopology input.topology_eq
  let := input.doubleMetric
  induction a using Quotient.inductionOn with
  | h p =>
    rcases p with ⟨b, s⟩
    have hsU : s ∈ U := haU
    let E := input.doubleChart e he hne
    let V := range (boundaryDoubleInteriorSheet U b) ∩ E.source
    have hV : IsOpen V :=
      (boundaryDoubleInteriorSheet_isOpenEmbedding U b).isOpen_range.inter E.open_source
    have haV : Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (b, s) ∈ V :=
      ⟨⟨⟨s, hsU⟩, rfl⟩, ha⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds haV)
    refine ⟨r, hr, ?_⟩
    intro x hx y hy
    obtain ⟨⟨u, hu⟩, hxe⟩ := hball hx
    obtain ⟨⟨v, hv⟩, hye⟩ := hball hy
    rcases hu with rfl
    rcases hv with rfl
    have hue : u.val ∈ e.source := by rw [input.doubleChart_source] at hxe; exact hxe
    have hve : v.val ∈ e.source := by rw [input.doubleChart_source] at hye; exact hye
    have hvalU : E (boundaryDoubleInteriorSheet U b u) = originalHalfPlaneDoubleMap (b, e u.val) :=
      input.doubleChart_apply e he hne b u.val hue
    have hvalV : E (boundaryDoubleInteriorSheet U b v) = originalHalfPlaneDoubleMap (b, e v.val) :=
      input.doubleChart_apply e he hne b v.val hve
    calc
      dist (E (boundaryDoubleInteriorSheet U b u)) (E (boundaryDoubleInteriorSheet U b v)) =
          dist (originalHalfPlaneDoubleMap (b, e u.val)) (originalHalfPlaneDoubleMap (b, e v.val)) :=
        congrArg₂ dist hvalU hvalV
      _ = dist (e u.val).val (e v.val).val := by
        cases b
        · exact (Hyperbolic.realGL_isometry UpperHalfPlane.J).dist_eq _ _
        · rfl
      _ = dist u.val v.val := (input.local_isometry e he).dist_eq
        (⟨u.val, hue⟩ : e.source) (⟨v.val, hve⟩ : e.source)
      _ = dist (boundaryDoubleInteriorSheet U b u) (boundaryDoubleInteriorSheet U b v) :=
        ((input.doubleMetric_sheet_isometry b).dist_eq u.val v.val).symm



private theorem originalDouble_cross_dist_near_boundary
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (o : S) (ho : o ∈ e.source) (hoB : o ∉ U) (R eps r : ℝ) :
    letI := input.metric.replaceTopology input.topology_eq
    letI := input.doubleMetric
    0 < r → 8 * r ≤ R → 8 * r ≤ eps →
      Metric.ball o R ⊆ e.source → Metric.ball (e o) eps ⊆ e.target →
      ∀ s t : S, dist s o < r → dist t o < r →
        dist (α := BoundaryDouble S (U : Set S)ᶜ)
      (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (true, s) : BoundaryDouble S (U : Set S)ᶜ)
          (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (false, t) : BoundaryDouble S (U : Set S)ᶜ) =
          dist (e s).val (UpperHalfPlane.J • (e t).val) := by
  let := input.metric.replaceTopology input.topology_eq
  let := input.doubleMetric
  let : Nonempty {b : S // b ∉ U} := input.boundary_nonempty.to_subtype
  intro hr hrR hreps hSource hTarget s t hs ht
  have hsE : s ∈ e.source := hSource (by change dist s o < R; linarith)
  have htE : t ∈ e.source := hSource (by change dist t o < R; linarith)
  have heo₀ : (e o).val.re = 0 := (input.chart_boundary_iff e he o ho).mp hoB
  have hes : dist (e s).val (e o).val = dist s o :=
    (input.local_isometry e he).dist_eq (⟨s, hsE⟩ : e.source) (⟨o, ho⟩ : e.source)
  have het : dist (e t).val (e o).val = dist t o :=
    (input.local_isometry e he).dist_eq (⟨t, htE⟩ : e.source) (⟨o, ho⟩ : e.source)
  have hHyp := Hyperbolic.reflected_dist_le_axis_route (e s).val (e t).val (e o).val heo₀
  rw [hes, het] at hHyp
  have hHypLt : dist (e s).val (UpperHalfPlane.J • (e t).val) < 2 * r :=
    lt_of_le_of_lt hHyp (by linarith)
  rw [input.doubleMetric_cross_dist]
  apply le_antisymm
  · obtain ⟨c, hc, hd⟩ := Hyperbolic.exists_axis_point_dist_eq_reflected
      (e s).val (e t).val (e s).property (e t).property
    have hcBound : dist (e s).val c ≤ dist (e s).val (UpperHalfPlane.J • (e t).val) := by
      rw [hd]
      exact le_add_of_nonneg_right dist_nonneg
    have hcClose : dist c (e o).val < eps := by
      have htri := dist_triangle c (e s).val (e o).val
      rw [dist_comm c (e s).val, hes] at htri
      linarith
    let ch : originalBorderedHalfPlane := ⟨c, by rw [hc]⟩
    have hcTarget : ch ∈ e.target := hTarget hcClose
    let b₀ : S := e.symm ch
    have hbE : b₀ ∈ e.source := e.map_target hcTarget
    have heb : e b₀ = ch := e.right_inv hcTarget
    have hbB : b₀ ∉ U := (input.chart_boundary_iff e he b₀ hbE).mpr (by
      change (e b₀).val.re = 0
      rw [heb]
      exact hc)
    have hsb : dist s b₀ = dist (e s).val c := by
      have h := (input.local_isometry e he).dist_eq (⟨s, hsE⟩ : e.source) (⟨b₀, hbE⟩ : e.source)
      change dist (e s).val (e b₀).val = dist s b₀ at h
      rw [heb] at h
      exact h.symm
    have htb : dist t b₀ = dist (e t).val c := by
      have h := (input.local_isometry e he).dist_eq (⟨t, htE⟩ : e.source) (⟨b₀, hbE⟩ : e.source)
      change dist (e t).val (e b₀).val = dist t b₀ at h
      rw [heb] at h
      exact h.symm
    calc
      (⨅ b : {b : S // b ∉ U}, dist s b.val + dist t b.val) ≤ dist s b₀ + dist t b₀ :=
        ciInf_le ⟨0, forall_mem_range.mpr (fun _ => add_nonneg dist_nonneg dist_nonneg)⟩
          (⟨b₀, hbB⟩ : {b : S // b ∉ U})
      _ = dist (e s).val (UpperHalfPlane.J • (e t).val) := by rw [hsb, htb]; exact hd.symm
  · apply le_ciInf
    intro b
    by_cases hbE : b.val ∈ e.source
    · have heb₀ : (e b.val).val.re = 0 := (input.chart_boundary_iff e he b.val hbE).mp b.property
      calc
        dist (e s).val (UpperHalfPlane.J • (e t).val) ≤
            dist (e s).val (e b.val).val + dist (e t).val (e b.val).val :=
          Hyperbolic.reflected_dist_le_axis_route (e s).val (e t).val (e b.val).val heb₀
        _ = dist s b.val + dist t b.val := congrArg₂ (fun a b : ℝ => a + b)
          ((input.local_isometry e he).dist_eq (⟨s, hsE⟩ : e.source) (⟨b.val, hbE⟩ : e.source))
          ((input.local_isometry e he).dist_eq (⟨t, htE⟩ : e.source) (⟨b.val, hbE⟩ : e.source))
    · have hbR : R ≤ dist b.val o := le_of_not_gt (fun h => hbE (hSource h))
      have htri := dist_triangle b.val s o
      rw [dist_comm b.val s] at htri
      have htb₀ : 0 ≤ dist t b.val := dist_nonneg
      have hfar : 2 * r ≤ dist s b.val + dist t b.val := by linarith
      exact hHypLt.le.trans hfar



theorem OriginalGeodesicBoundaryInput.doubleChart_locally_isometric_of_boundary
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty) (a : BoundaryDouble S (U : Set S)ᶜ)
    (ha : a ∈ (input.doubleChart e he hne).source) (haB : boundaryDoubleBase a ∉ U) :
    letI := input.doubleMetric
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball a r, ∀ y ∈ Metric.ball a r,
      dist (input.doubleChart e he hne x) (input.doubleChart e he hne y) = dist x y := by
  let := input.metric.replaceTopology input.topology_eq
  let := input.doubleMetric
  induction a using Quotient.inductionOn with
  | h p =>
    rcases p with ⟨b, o⟩
    have hoB : o ∉ U := haB
    have ho : o ∈ e.source := by rw [input.doubleChart_source] at ha; exact ha
    obtain ⟨R, hR, hSource⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds ho)
    obtain ⟨eps, heps, hTarget⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source ho))
    let r := min R eps / 8
    have hr : 0 < r := by dsimp [r]; positivity
    have hrR : 8 * r ≤ R := by dsimp [r]; linarith [min_le_left R eps]
    have hreps : 8 * r ≤ eps := by dsimp [r]; linarith [min_le_right R eps]
    refine ⟨r, hr, ?_⟩
    intro x hx y hy
    induction x using Quotient.inductionOn with
    | h p =>
      induction y using Quotient.inductionOn with
      | h q =>
        rcases p with ⟨bx, s⟩
        rcases q with ⟨byy, t⟩
        have hs : dist s o < r := lt_of_le_of_lt
          (input.doubleBase_dist_le
            (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (bx, s))
            (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (b, o))) hx
        have ht : dist t o < r := lt_of_le_of_lt
          (input.doubleBase_dist_le
            (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (byy, t))
            (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (b, o))) hy
        have hsE : s ∈ e.source := hSource (by change dist s o < R; linarith)
        have htE : t ∈ e.source := hSource (by change dist t o < R; linarith)
        rw [input.doubleChart_apply e he hne bx s hsE, input.doubleChart_apply e he hne byy t htE]
        have heDist : dist (e s).val (e t).val = dist s t :=
          (input.local_isometry e he).dist_eq (⟨s, hsE⟩ : e.source) (⟨t, htE⟩ : e.source)
        cases bx <;> cases byy
        · calc
            dist (UpperHalfPlane.J • (e s).val) (UpperHalfPlane.J • (e t).val) =
                dist (e s).val (e t).val := (Hyperbolic.realGL_isometry UpperHalfPlane.J).dist_eq _ _
            _ = dist s t := heDist
            _ = _ := ((input.doubleMetric_sheet_isometry false).dist_eq s t).symm
        · calc
            dist (UpperHalfPlane.J • (e s).val) (e t).val =
                dist (e t).val (UpperHalfPlane.J • (e s).val) := dist_comm _ _
            _ = _ := (originalDouble_cross_dist_near_boundary input e he o ho hoB R eps r
              hr hrR hreps hSource hTarget t s ht hs).symm
            _ = _ := dist_comm _ _
        · exact (originalDouble_cross_dist_near_boundary input e he o ho hoB R eps r
            hr hrR hreps hSource hTarget s t hs ht).symm
        · exact heDist.trans ((input.doubleMetric_sheet_isometry true).dist_eq s t).symm

/-- Every actual doubled chart preserves the constructed complete metric on a
neighbourhood of each point, including the retained boundary seam. -/
theorem OriginalGeodesicBoundaryInput.doubleChart_locally_isometric
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty) (a : BoundaryDouble S (U : Set S)ᶜ)
    (ha : a ∈ (input.doubleChart e he hne).source) :
    letI := input.doubleMetric
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball a r, ∀ y ∈ Metric.ball a r,
      dist (input.doubleChart e he hne x) (input.doubleChart e he hne y) = dist x y := by
  by_cases hU : boundaryDoubleBase a ∈ U
  · exact input.doubleChart_locally_isometric_of_interior e he hne a ha hU
  · exact input.doubleChart_locally_isometric_of_boundary e he hne a ha hU

end LowDimensionalTopology.Geometry.Surfaces
