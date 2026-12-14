module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CoveringProjectionVariation
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardCutUniformCompletion
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardConvexCutCompletion
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFinitePantsData
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsNielsenExtension
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsNielsenExtension

/-!
# Original path length and genuine intrinsic cut completion

The full infimum of metric BV variations of actual paths is identified with
the same exact-stabilizer kernel distance, using genuine continuous lifts
and native geodesics. An original metric with those same point distances
therefore has the original prescribed path-length infimum, without an infimum
certificate. The genuine uniform completion is then constructed on the same
piece. Its projection range is the original closure whenever the actual
projected closed lift is closed; canonical funnels supply that geometric
closedness separately.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology UniformSpace
open scoped UpperHalfPlane unitInterval ENNReal
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
open LowDimensionalTopology.Unproved.Teichmuller

/-- A proof-only copy keeps the two actual point metrics separate during
variation comparison; every point is immediately mapped back to X. -/
private structure OriginalMetricComparisonCarrier (X : Type) where
  point : X

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X) (s : M.discCover ⁻¹' P)

set_option backward.isDefEq.respectTransparency false in
/-- The true all-path metric BV infimum on the original open region equals
the metric of its actual convex exact-stabilizer kernel. -/
theorem originalModel_pathLengthInf_eq_kernel_distance
    (hP : IsOpen P) (hconn : IsPathConnected P)
    (hconv : HConvex ((pantsNielsenExtensionModel M P s).halfPlaneCover ⁻¹' pantsNielsenKernel M P s))
    (a b : P) :
    letI := M.metricSpace
    (⨅ γ : Path a.val b.val, ⨅ (_hγ : ∀ t : I, γ t ∈ P), eVariationOn γ univ) =
      ENNReal.ofReal ((pantsNielsenExtensionModel M P s).distance
        (openLiftKernelHomeomorph M P s hP hconn a).val
        (openLiftKernelHomeomorph M P s hP hconn b).val) := by
  let N := pantsNielsenExtensionModel M P s
  let E := openLiftKernelHomeomorph M P s hP hconn
  let f := pantsNielsenExtensionProjection M P s
  let := M.metricSpace
  let := N.metricSpace
  have hcover (z : ℍ) : f (N.halfPlaneCover z) = M.halfPlaneCover z := rfl
  apply le_antisymm
  · obtain ⟨z, hz⟩ := N.halfPlaneCover_surjective (E a).val
    obtain ⟨w, hw, hd⟩ := N.exists_distance_realizing_halfPlane_lift z (E b).val
    let δ := halfPlaneGeodesicPath z w
    have hzM : M.halfPlaneCover z = a.val := hcover z ▸
      (congrArg f hz).trans (openLiftKernelHomeomorph_original_projection M P s hP hconn a)
    have hwM : M.halfPlaneCover w = b.val := hcover w ▸
      (congrArg f hw).trans (openLiftKernelHomeomorph_original_projection M P s hP hconn b)
    let γ : Path a.val b.val :=
      { toFun := M.halfPlaneCover ∘ δ
        continuous_toFun := M.halfPlaneCover_covering.continuous.comp δ.continuous
        source' := by change M.halfPlaneCover (δ 0) = _; rw [δ.source, hzM]
        target' := by change M.halfPlaneCover (δ 1) = _; rw [δ.target, hwM] }
    have hmem (t : I) : γ t ∈ P := by
      have hzt : N.halfPlaneCover z ∈ pantsNielsenKernel M P s := hz.symm ▸ (E a).property
      have hwt : N.halfPlaneCover w ∈ pantsNielsenKernel M P s := hw.symm ▸ (E b).property
      have ht := halfPlaneGeodesicPath_mem hconv hzt hwt t
      change M.halfPlaneCover (δ t) ∈ P
      rw [← hcover]
      exact openLiftKernel_projection_mem M P s hP hconn ⟨_, ht⟩
    calc
      (⨅ γ : Path a.val b.val, ⨅ (_hγ : ∀ t : I, γ t ∈ P), eVariationOn γ univ) ≤
          eVariationOn γ univ := iInf_le_of_le γ (iInf_le _ hmem)
      _ = eVariationOn δ univ := M.halfPlaneCover_curve_variation δ δ.continuous
      _ = edist z w := halfPlaneGeodesicPath_variation z w
      _ = _ := by rw [edist_dist, ← hd, hz]
  · apply le_iInf
    intro γ
    apply le_iInf
    intro hmem
    let c : C(I, P) := ⟨fun t => ⟨γ t, hmem t⟩, γ.continuous.subtype_mk _⟩
    let α : C(I, PantsNielsenExtension M P s) :=
      (⟨Subtype.val, continuous_subtype_val⟩ : C(pantsNielsenKernel M P s, PantsNielsenExtension M P s)).comp
        ((ContinuousMap.ofClass E).comp c)
    have hα₀ : α 0 = (E a).val := by
      apply congrArg (fun p : P => (E p).val)
      exact Subtype.ext γ.source
    have hα₁ : α 1 = (E b).val := by
      apply congrArg (fun p : P => (E p).val)
      exact Subtype.ext γ.target
    have hproj : f ∘ α = γ := by
      funext t
      exact openLiftKernelHomeomorph_original_projection M P s hP hconn (c t)
    have hvar := eVariationOn_eq_of_halfPlaneCover_square M N f hcover α α.continuous
    rw [hproj] at hvar
    calc
      ENNReal.ofReal (N.distance (E a).val (E b).val) = edist (α 0) (α 1) := by
        rw [hα₀, hα₁, edist_dist]
        rfl
      _ ≤ eVariationOn α univ := eVariationOn.edist_le α (mem_univ (0 : I)) (mem_univ (1 : I))
      _ = eVariationOn γ univ := hvar

section OriginalMetric
variable {U : TopologicalSpace.Opens X} {A : RiemannAtlas U}
  (G : OriginalCompleteGeodesicBoundaryMetric U A)

set_option backward.isDefEq.respectTransparency false in
/-- Matching the actual point distances transports the proved all-path
comparison to the unchanged original metric and its literal path infimum. -/
theorem originalRegionLengthInf_eq_hubbardPieceLengthInf
    (hmetric : ∀ x y : X, (letI := G.metric; dist x y) = M.distance x y)
    (hP : IsOpen P) (hconn : IsPathConnected P)
    (hconv : HConvex ((pantsNielsenExtensionModel M P s).halfPlaneCover ⁻¹' pantsNielsenKernel M P s))
    (a b : P) : originalRegionLengthInf G P a b = hubbardPieceLengthInf M P a b := by
  have hvar (γ : I → X) :
      (letI := G.metric.replaceTopology G.topology_eq; eVariationOn γ univ) =
        (letI := M.metricSpace; eVariationOn γ univ) := by
    let : MetricSpace (OriginalMetricComparisonCarrier X) :=
      MetricSpace.induced OriginalMetricComparisonCarrier.point
        (by intro x y h; cases x; cases y; cases h; rfl) M.metricSpace
    have hM : (letI := M.metricSpace; eVariationOn γ univ) =
        eVariationOn (fun t : I => (⟨γ t⟩ : OriginalMetricComparisonCarrier X)) univ := by
      let := M.metricSpace
      exact Auxiliary.Topology.eVariationOn_eq_of_pair_edist_eq γ
        (fun t : I => (⟨γ t⟩ : OriginalMetricComparisonCarrier X)) univ
        (fun _ _ _ _ => rfl)
    have hG : (letI := G.metric.replaceTopology G.topology_eq; eVariationOn γ univ) =
        eVariationOn (fun t : I => (⟨γ t⟩ : OriginalMetricComparisonCarrier X)) univ := by
      let := G.metric.replaceTopology G.topology_eq
      apply Auxiliary.Topology.eVariationOn_eq_of_pair_edist_eq γ
        (fun t : I => (⟨γ t⟩ : OriginalMetricComparisonCarrier X)) univ
      intro u _hu v _hv
      rw [edist_dist, edist_dist]
      exact congrArg ENNReal.ofReal (hmetric (γ u) (γ v))
    exact hG.trans hM.symm
  calc
    originalRegionLengthInf G P a b =
        (letI := M.metricSpace; ⨅ γ : Path a.val b.val,
          ⨅ (_hγ : ∀ t : I, γ t ∈ P), eVariationOn γ univ) := by
      unfold originalRegionLengthInf
      apply iInf_congr
      intro γ
      apply iInf_congr
      intro _hγ
      exact hvar γ
    _ = hubbardPieceLengthInf M P a b :=
      (originalModel_pathLengthInf_eq_kernel_distance M P s hP hconn hconv a b).trans
        (openLiftKernel_hubbard_lengthInf_eq_distance M P s hP hconn hconv a b).symm

end OriginalMetric

/-- The range of the literal completed-cut projection has actual closed-lift
representatives; this is an equality of the original ambient point sets. -/
theorem hubbardCut_projection_range_closedLift (W : HubbardCutCompletion M P s) :
    range W.projection = M.discCover '' hubbardClosedLift M P s := by
  apply subset_antisymm
  · rintro x ⟨a, rfl⟩
    obtain ⟨u, rfl⟩ := hubbardCutProjection_surjective M P s a
    exact ⟨u.val, u.property, (W.projection_lift u).symm⟩
  · rintro x ⟨u, hu, rfl⟩
    exact ⟨hubbardCutProjection M P s ⟨u, hu⟩, W.projection_lift ⟨u, hu⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Closedness of the actual projected closed lift identifies the entire
completion projection range with the original ambient closure, with no
surjectivity-to-closure certificate assumed. -/
theorem hubbardCut_projection_range_eq_closure
    (hconn : IsPathConnected P) (hclosed : IsClosed (M.discCover '' hubbardClosedLift M P s))
    (W : HubbardCutCompletion M P s) : range W.projection = closure P := by
  apply subset_antisymm
  · rw [hubbardCut_projection_range_closedLift M P s W, hubbardClosedLift]
    calc
      M.discCover '' closure (connectedComponentIn (M.discCover ⁻¹' P) s.val) ⊆
          closure (M.discCover '' connectedComponentIn (M.discCover ⁻¹' P) s.val) :=
        image_closure_subset_closure_image M.discCover_covering.continuous
      _ = closure P := congrArg closure (discCover_component_image M P hconn s)
  · apply closure_minimal
    · intro x hx
      exact ⟨W.inclusion ⟨x, hx⟩, W.projection_inclusion ⟨x, hx⟩⟩
    · rw [hubbardCut_projection_range_closedLift M P s W]
      exact hclosed

set_option backward.isDefEq.respectTransparency false in
/-- Construct the exact original uniform cut completion from the actual
convex Hubbard cut. The original path-BV distance equality and projection
range are derived, rather than supplied as completion certificates. -/
def originalHubbardIntrinsicCompletion
    {U : TopologicalSpace.Opens X} {A : RiemannAtlas U}
    (G : OriginalCompleteGeodesicBoundaryMetric U A)
    (hmetric : ∀ x y : X, (letI := G.metric; dist x y) = M.distance x y)
    (hP : IsOpen P) (hconn : IsPathConnected P)
    (hconv : HConvex ((pantsNielsenExtensionModel M P s).halfPlaneCover ⁻¹' pantsNielsenKernel M P s))
    (hclosed : IsClosed (M.discCover '' hubbardClosedLift M P s))
    (W : HubbardCutCompletion M P s) : OriginalIntrinsicCutCompletion G P := by
  letI := W.cutMetric
  letI := W.openMetric
  let e := W.uniformCompletionIsometry
  refine {
    metric := W.openMetric
    topology_eq := rfl
    distance_original := ?_
    projection := W.projection.comp ⟨e, e.continuous⟩
    projection_inclusion := ?_
    projection_range := ?_ }
  · intro a b
    change (letI := W.openMetric; edist a b) = originalRegionLengthInf G P a b
    calc
      (letI := W.openMetric; edist a b) =
          (letI := W.metric; edist (W.inclusion a) (W.inclusion b)) := rfl
      _ = hubbardPieceLengthInf M P a b := W.distance_original a b
      _ = originalRegionLengthInf G P a b :=
        (originalRegionLengthInf_eq_hubbardPieceLengthInf M P s G hmetric hP hconn hconv a b).symm
  · intro a
    change W.projection (W.uniformCompletionIsometry (a : Completion P)) = a.val
    rw [W.uniformCompletionIsometry_coe]
    exact W.projection_inclusion a
  · change range (fun x : Completion P => W.projection (e x)) = closure P
    rw [← hubbardCut_projection_range_eq_closure M P s hconn hclosed W]
    apply subset_antisymm
    · rintro y ⟨x, rfl⟩
      exact ⟨e x, rfl⟩
    · rintro y ⟨w, rfl⟩
      obtain ⟨x, rfl⟩ := e.surjective w
      exact ⟨x, rfl⟩

end LowDimensionalTopology.Geometry.Surfaces
