module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCompletedPantsLocalGeometry
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.LocalIsometryAreaTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSurfaceAreaLocalFiniteness

/-! Finite area of the unchanged original carrier follows from its actual
finite family of intrinsically completed standard pants. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Complex.UnitDisc unitInterval ENNReal
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian
open LowDimensionalTopology.Unproved.Teichmuller

namespace OriginalFiniteCompletedPants
variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  {G : OriginalCompleteGeodesicBoundaryMetric U A} (P : OriginalFiniteCompletedPants G)

/-- The actual open core is projected through the supplied completion map,
without choosing a new original surface or changing any point of the piece. -/
def openCoreProjection (j : HubbardPieceIndex P.curves) :
    C(threeBoundaryOpenCore (P.models j).disc (P.models j).non_elementary, S) where
  toFun z := (P.pieces j).project ((P.equivalence j).symm
    ⟨z.val, threeBoundaryOpenCore_subset_closed _ _ z.property⟩)
  continuous_toFun := (P.pieces j).project.continuous.comp ((P.equivalence j).symm.continuous.comp
    (continuous_subtype_val.subtype_mk _))

/-- Every actual open-core point is the image of an original interior point
under the unchanged inclusion into the given intrinsic completion. -/
theorem openCoreProjection_exists_original (j : HubbardPieceIndex P.curves)
    (z : threeBoundaryOpenCore (P.models j).disc (P.models j).non_elementary) :
    ∃ a : j.val, a.val ∈ U ∧
      P.equivalence j ((P.pieces j).inclusion a) =
        ⟨z.val, threeBoundaryOpenCore_subset_closed _ _ z.property⟩ ∧
      P.openCoreProjection j z = a.val := by
  have hz : (⟨z.val, threeBoundaryOpenCore_subset_closed _ _ z.property⟩ : (P.models j).Core) ∈
      (P.models j).openCore := z.property
  obtain ⟨w, ⟨a, ha, rfl⟩, he⟩ := (P.interior_eq j).symm.subset hz
  refine ⟨a, ha, he, ?_⟩
  change (P.pieces j).project ((P.equivalence j).symm _) = a.val
  rw [← he, (P.equivalence j).symm_apply_apply]
  exact (P.pieces j).projection_inclusion a

/-- The open-core projection covers exactly the same original interior piece. -/
theorem range_openCoreProjection (j : HubbardPieceIndex P.curves) :
    range (P.openCoreProjection j) = j.val ∩ (U : Set S) := by
  apply subset_antisymm
  · rintro y ⟨z, rfl⟩
    obtain ⟨a, ha, _he, hz⟩ := P.openCoreProjection_exists_original j z
    rw [hz]
    exact ⟨a.property, ha⟩
  · intro y hy
    let a : j.val := ⟨y, hy.1⟩
    have hz : P.equivalence j ((P.pieces j).inclusion a) ∈ (P.models j).openCore :=
      (P.interior_eq j).subset ⟨_, ⟨a, hy.2, rfl⟩, rfl⟩
    let z : threeBoundaryOpenCore (P.models j).disc (P.models j).non_elementary :=
      ⟨(P.equivalence j ((P.pieces j).inclusion a)).val, hz⟩
    refine ⟨z, ?_⟩
    change (P.pieces j).project ((P.equivalence j).symm _) = y
    have he : (⟨z.val, threeBoundaryOpenCore_subset_closed _ _ z.property⟩ : (P.models j).Core) =
        P.equivalence j ((P.pieces j).inclusion a) := Subtype.ext rfl
    rw [he, (P.equivalence j).symm_apply_apply]
    exact (P.pieces j).projection_inclusion a

set_option backward.isDefEq.respectTransparency false in
/-- Intrinsic completion distances and the actual core metric imply local
preservation of the original point distances on every open-core point. -/
theorem openCoreProjection_locally_isometric (j : HubbardPieceIndex P.curves)
    (z : threeBoundaryOpenCore (P.models j).disc (P.models j).non_elementary) :
    ∃ W : Set (threeBoundaryOpenCore (P.models j).disc (P.models j).non_elementary),
      W ∈ 𝓝 z ∧ ∀ a ∈ W, ∀ b ∈ W,
        (P.models j).model.distance a.val b.val =
          G.metric.dist (P.openCoreProjection j a) (P.openCoreProjection j b) := by
  let := G.metric.replaceTopology G.topology_eq
  obtain ⟨c, _hc, _hec, hzc⟩ := P.openCoreProjection_exists_original j z
  obtain ⟨V, hVo, hcV, _hVP, hdist⟩ :=
    Auxiliary.Topology.exists_local_region_variationInf_eq_edist G.length_distance
      j.val (P.isOpen_piece j) c.val c.property
  refine ⟨P.openCoreProjection j ⁻¹' V,
    (P.openCoreProjection j).continuous.continuousAt.preimage_mem_nhds (by rw [hzc]; exact hVo.mem_nhds hcV), ?_⟩
  intro a ha b hb
  obtain ⟨c, _hc, hec, hac⟩ := P.openCoreProjection_exists_original j a
  obtain ⟨d, _hd, hed, hbd⟩ := P.openCoreProjection_exists_original j b
  have hcV : c.val ∈ V := hac ▸ ha
  have hdV : d.val ∈ V := hbd ▸ hb
  have hpoint : ENNReal.ofReal ((P.models j).model.distance a.val b.val) = edist c.val d.val := by
    let := (P.pieces j).completedMetric
    have h := P.distance_eq j ((P.pieces j).inclusion c) ((P.pieces j).inclusion d)
    rw [(P.models j).lengthInf_eq_distance, hec, hed] at h
    have hcoe : edist ((P.pieces j).inclusion c) ((P.pieces j).inclusion d) =
        @edist j.val ((P.pieces j).metric.replaceTopology (P.pieces j).topology_eq).toEDist c d := by
      exact @UniformSpace.Completion.coe_isometry j.val
        ((P.pieces j).metric.replaceTopology (P.pieces j).topology_eq).toPseudoMetricSpace c d
    have hcd : @edist j.val
        ((P.pieces j).metric.replaceTopology (P.pieces j).topology_eq).toEDist c d =
        originalRegionLengthInf G j.val c d := (P.pieces j).distance_original c d
    exact h.symm.trans (hcoe.trans (hcd.trans (hdist c d hcV hdV)))
  rw [hac, hbd]
  have h := congrArg ENNReal.toReal hpoint
  have hnon : 0 ≤ (P.models j).model.distance a.val b.val := by
    let := (P.models j).model.metricSpace
    exact dist_nonneg
  rw [ENNReal.toReal_ofReal hnon, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg] at h
  exact h


section AmbientArea
variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {R : RiemannSurface Y} (M : HyperbolicSurfaceModel R)
  (i : S → Y) (hi : Continuous i)
  (hmetric : ∀ a b : S, M.distance (i a) (i b) = G.metric.dist a b)

include P hi hmetric

/-- The actual interior of each original piece has finite area in any
ambient model preserving the unchanged original point distances. -/
theorem areaMeasure_openCoreProjection_lt_top (j : HubbardPieceIndex P.curves) :
    M.areaMeasure (range (i ∘ P.openCoreProjection j)) < ⊤ := by
  let m := P.models j
  let : MeasurableSpace (MobiusDomainQuotient m.disc.domain) := borel _
  let : BorelSpace (MobiusDomainQuotient m.disc.domain) := ⟨rfl⟩
  have hloc : ∀ z : threeBoundaryOpenCore m.disc m.non_elementary,
      ∃ W : Set (threeBoundaryOpenCore m.disc m.non_elementary), W ∈ 𝓝 z ∧
        ∀ a ∈ W, ∀ b ∈ W,
          M.distance (i (P.openCoreProjection j a)) (i (P.openCoreProjection j b)) =
            m.model.distance a.val b.val := by
    intro z
    obtain ⟨W, hW, hdist⟩ := P.openCoreProjection_locally_isometric j z
    refine ⟨W, hW, ?_⟩
    intro a ha b hb
    exact (hmetric _ _).trans (hdist a ha b hb).symm
  have hle := m.model.areaMeasure_range_le_of_locally_isometric M
    (threeBoundaryOpenCore m.disc m.non_elementary) (isOpen_threeBoundaryOpenCore _ _)
    (i ∘ P.openCoreProjection j) (hi.comp (P.openCoreProjection j).continuous) hloc
  exact hle.trans_lt ((measure_mono (threeBoundaryOpenCore_subset_closed _ _)).trans_lt
    m.areaMeasure_core_lt_top)

/-- A completed piece is covered by its actual original interior and the
finitely many original compact cuff circles. -/
theorem areaMeasure_pieceProjection_lt_top (j : HubbardPieceIndex P.curves) :
    M.areaMeasure (i '' range (P.pieces j).project) < ⊤ := by
  have hsub : i '' range (P.pieces j).project ⊆
      range (i ∘ P.openCoreProjection j) ∪
        ⋃ k : Fin (P.models j).cuffs,
          range (fun t : Circle => i ((P.pieces j).project (P.cuffs j k t))) := by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    by_cases ha : a ∈ (P.pieces j).inclusion '' {x : j.val | x.val ∈ U}
    · obtain ⟨b, hb, rfl⟩ := ha
      left
      have hp : (P.pieces j).project ((P.pieces j).inclusion b) ∈ j.val ∩ (U : Set S) := by
        have hproj : (P.pieces j).project ((P.pieces j).inclusion b) = b.val :=
          (P.pieces j).projection_inclusion b
        rw [hproj]
        exact ⟨b.property, hb⟩
      obtain ⟨z, hz⟩ := (P.range_openCoreProjection j).symm.subset hp
      exact ⟨z, congrArg i hz⟩
    · right
      have hcuff : a ∈ ⋃ k, range (P.cuffs j k) := by
        rw [P.cuffs_cover j]
        exact ha
      obtain ⟨k, t, ht⟩ := mem_iUnion.mp hcuff
      exact mem_iUnion.mpr ⟨k, t, congrArg (fun x => i ((P.pieces j).project x)) ht⟩
  have hfinite : M.areaMeasure (⋃ k : Fin (P.models j).cuffs,
      range (fun t : Circle => i ((P.pieces j).project (P.cuffs j k t)))) < ⊤ := by
    apply (measure_iUnion_le _).trans_lt
    rw [tsum_fintype]
    apply ENNReal.sum_lt_top.mpr
    intro k _hk
    apply M.areaMeasure_compact_lt_top
    exact isCompact_range (hi.comp ((P.pieces j).project.continuous.comp (P.cuffs j k).continuous))
  exact (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨P.areaMeasure_openCoreProjection_lt_top M i hi hmetric j, hfinite⟩))

/-- A finite family of the supplied actual completed pants forces finite
area of the entire unchanged original carrier in every isometric ambient
hyperbolic model. No finite-presentation hypothesis is required. -/
theorem areaMeasure_range_lt_top : M.areaMeasure (range i) < ⊤ := by
  let := P.finite_pieces.fintype
  have hsub : range i ⊆ ⋃ j : HubbardPieceIndex P.curves, i '' range (P.pieces j).project := by
    rintro _ ⟨s, rfl⟩
    have hs : s ∈ ⋃ j : HubbardPieceIndex P.curves, range (P.pieces j).project := by
      rw [P.projection_cover]
      trivial
    obtain ⟨j, hj⟩ := mem_iUnion.mp hs
    exact mem_iUnion.mpr ⟨j, s, hj, rfl⟩
  apply (measure_mono hsub).trans_lt
  apply (measure_iUnion_le _).trans_lt
  rw [tsum_fintype]
  apply ENNReal.sum_lt_top.mpr
  intro j _hj
  exact P.areaMeasure_pieceProjection_lt_top M i hi hmetric j

end AmbientArea

end OriginalFiniteCompletedPants
end LowDimensionalTopology.Geometry.Surfaces
