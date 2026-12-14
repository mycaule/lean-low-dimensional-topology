/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.RoundCoreDoublePatches

/-! Actual open annular charts across both banks of a retained double. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
namespace LowDimensionalTopology.Geometry.Surfaces
namespace RoundCoreCollars
variable {X : Type} [TopologicalSpace X] {K : Set X} (D : RoundCoreCollars K)

theorem positive_preimage_doublePatch (i : Fin D.count) :
    D.positive ⁻¹' (D.doublePatch i '' D.doubleAnnulus i) =
      Subtype.val ⁻¹' ((D.e i).target ∩ (D.e i).symm ⁻¹' Metric.ball (0 : ℂ) (D.r i)) := by
  ext x
  constructor
  · rintro ⟨z, hz, he⟩
    obtain ⟨ha, hx⟩ := (D.doublePatch_eq_positive_iff i (D.doubleAnnulus_subset i hz) x).mp he
    have hs := D.band i z ha hz.2.le
    change x.val ∈ (D.e i).target ∧ (D.e i).symm x.val ∈ Metric.ball (0 : ℂ) (D.r i)
    rw [← hx, (D.e i).left_inv hs]
    exact ⟨(D.e i).map_source hs, by simpa using hz.2⟩
  · rintro ⟨hx, hz⟩
    have hr : ‖(D.e i).symm x.val‖ < D.r i := by
      simpa only [Metric.mem_ball, dist_zero_right] using
        (show (D.e i).symm x.val ∈ Metric.ball (0 : ℂ) (D.r i) from hz)
    have he := (D.e i).right_inv hx
    have hnorm : 1 ≤ ‖(D.e i).symm x.val‖ :=
      (D.side i _ ((D.e i).map_target hx)).mp (he.symm ▸ x.property)
    have hlow : (D.r i)⁻¹ < 1 := by
      simpa using (inv_lt_inv₀ (zero_lt_one.trans (D.one_lt i)) zero_lt_one).mpr (D.one_lt i)
    refine ⟨_, ⟨hlow.trans_le hnorm, hr⟩, ?_⟩
    exact (D.doublePatch_eq_positive_iff i ⟨(hlow.trans_le hnorm).le, hr.le⟩ x).mpr ⟨hnorm, he⟩

theorem negative_preimage_doublePatch (i : Fin D.count) :
    D.negative ⁻¹' (D.doublePatch i '' D.doubleAnnulus i) =
      Subtype.val ⁻¹' ((D.e i).target ∩ (D.e i).symm ⁻¹' Metric.ball (0 : ℂ) (D.r i)) := by
  ext x
  constructor
  · rintro ⟨z, hz, he⟩
    obtain ⟨ha, hx⟩ := (D.doublePatch_eq_negative_iff i (D.doubleAnnulus_subset i hz) x).mp he
    have hr := D.circleReflection_mem_doubleAnnulus hz
    have hs := D.band i _ ha hr.2.le
    change x.val ∈ (D.e i).target ∧ (D.e i).symm x.val ∈ Metric.ball (0 : ℂ) (D.r i)
    rw [← hx, (D.e i).left_inv hs]
    exact ⟨(D.e i).map_source hs, by simpa using hr.2⟩
  · rintro ⟨hx, hz⟩
    have hr : ‖(D.e i).symm x.val‖ < D.r i := by
      simpa only [Metric.mem_ball, dist_zero_right] using
        (show (D.e i).symm x.val ∈ Metric.ball (0 : ℂ) (D.r i) from hz)
    have he := (D.e i).right_inv hx
    have hnorm : 1 ≤ ‖(D.e i).symm x.val‖ :=
      (D.side i _ ((D.e i).map_target hx)).mp (he.symm ▸ x.property)
    have hlow : (D.r i)⁻¹ < 1 := by
      simpa using (inv_lt_inv₀ (zero_lt_one.trans (D.one_lt i)) zero_lt_one).mpr (D.one_lt i)
    have ha : (D.e i).symm x.val ∈ D.doubleAnnulus i := ⟨hlow.trans_le hnorm, hr⟩
    have hb := D.circleReflection_mem_doubleAnnulus ha
    refine ⟨circleReflection ((D.e i).symm x.val), hb, ?_⟩
    apply (D.doublePatch_eq_negative_iff i (D.doubleAnnulus_subset i hb) x).mpr
    simpa using And.intro hnorm he

theorem isOpen_doublePatch_image (i : Fin D.count) :
    IsOpen (D.doublePatch i '' D.doubleAnnulus i) := by
  apply ClosedGluing.isOpen_of_preimages
  · rw [← show D.positive = ClosedGluing.inl from rfl, D.positive_preimage_doublePatch]
    exact ((D.e i).symm.isOpen_inter_preimage Metric.isOpen_ball).preimage continuous_subtype_val
  · rw [← show D.negative = ClosedGluing.inr from rfl, D.negative_preimage_doublePatch]
    exact ((D.e i).symm.isOpen_inter_preimage Metric.isOpen_ball).preimage continuous_subtype_val

theorem doublePatch_images_disjoint : Pairwise fun i j =>
    Disjoint (D.doublePatch i '' D.doubleAnnulus i) (D.doublePatch j '' D.doubleAnnulus j) := by
  intro i j hij
  apply disjoint_left.mpr
  intro y hi hj
  have hy : y ∈ range D.positive ∪ range D.negative := D.positive_union_negative.symm ▸ mem_univ _
  rcases hy with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact disjoint_left.mp (D.disjoint hij)
      ((D.positive_preimage_doublePatch i).subset (mem_preimage.mpr hi)).1
      ((D.positive_preimage_doublePatch j).subset (mem_preimage.mpr hj)).1
  · exact disjoint_left.mp (D.disjoint hij)
      ((D.negative_preimage_doublePatch i).subset (mem_preimage.mpr hi)).1
      ((D.negative_preimage_doublePatch j).subset (mem_preimage.mpr hj)).1

variable [T2Space X]

theorem exists_double_chart (i : Fin D.count) :
    ∃ b : OpenPartialHomeomorph ℂ D.Double,
      b.source = D.doubleAnnulus i ∧ EqOn b (D.doublePatch i) b.source := by
  let := D.double_t2Space
  let C := D.doubleClosedAnnulus i
  let : CompactSpace C := isCompact_iff_compactSpace.mp (D.isCompact_doubleClosedAnnulus i)
  have hc : IsClosedEmbedding (C.domRestrict (D.doublePatch i)) :=
    (continuousOn_iff_continuous_domRestrict.mp (D.doublePatch_continuousOn i)).isClosedEmbedding
      (fun x y h => Subtype.ext (D.doublePatch_injOn i x.property y.property h))
  let B := D.doubleAnnulus i
  let e : B → C := Set.inclusion (D.doubleAnnulus_subset i)
  have he : IsEmbedding e := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  have h : IsOpenEmbedding (B.domRestrict (D.doublePatch i)) := by
    refine ⟨hc.isEmbedding.comp he, ?_⟩
    rw [range_domRestrict]
    exact D.isOpen_doublePatch_image i
  have hne : B.Nonempty := by
    refine ⟨1, ?_, ?_⟩
    · simpa using (inv_lt_inv₀ (zero_lt_one.trans (D.one_lt i)) zero_lt_one).mpr (D.one_lt i)
    · simpa using D.one_lt i
  obtain ⟨b, hb, ha⟩ := exists_open_chart_of_subtype (D.isOpen_doubleAnnulus i) hne _ h
  exact ⟨b, hb, fun z hz => ha ⟨z, hb.subset hz⟩⟩

end RoundCoreCollars
end LowDimensionalTopology.Geometry.Surfaces
