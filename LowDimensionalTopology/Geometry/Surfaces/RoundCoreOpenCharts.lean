/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.RoundCorePatches

/-! Open charts through the seams and on the original interior. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Surfaces


namespace RoundCoreCollars
variable {X : Type} [TopologicalSpace X] {K : Set X} (D : RoundCoreCollars K)

theorem core_mem_caps_iff (x : K) : D.core x ∈ range D.caps ↔ x.val ∈ frontier K := by
  rw [D.boundary]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨⟨i, z⟩, hx, _⟩ := (D.core_eq_caps_iff x p).mp hp.symm
    exact mem_iUnion.mpr ⟨i, z, z.property, congrArg Subtype.val hx⟩
  · intro hx
    obtain ⟨i, z, hz, he⟩ := mem_iUnion.mp hx
    let p : Fin D.count × Circle := (i, ⟨z, hz⟩)
    exact ⟨rim p, ((D.core_eq_caps_iff x (rim p)).mpr ⟨p, Subtype.ext he, rfl⟩).symm⟩

theorem core_mem_caps_iff_not_interior (x : K) :
    D.core x ∈ range D.caps ↔ x.val ∉ interior K := by
  rw [D.core_mem_caps_iff, frontier]
  exact and_iff_right (subset_closure x.property)

theorem cap_preimage_patch (i : Fin D.count) :
    D.caps ⁻¹' (D.patch i '' Metric.ball (0 : ℂ) (D.r i)) =
      Prod.fst ⁻¹' ({i} : Set (Fin D.count)) := by
  ext p
  constructor
  · rintro ⟨z, hz, he⟩
    exact ((D.patch_eq_caps_iff i (by simpa using (Metric.ball_subset_closedBall hz :
      z ∈ Metric.closedBall (0 : ℂ) (D.r i))) p).mp he).1.symm
  · intro h
    have hm : ‖p.2.val‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using p.2.property
    have hr := hm.trans_lt (D.one_lt i)
    exact ⟨p.2.val, by simpa using hr, (D.patch_eq_caps_iff i hr.le p).mpr
      ⟨(show p.1 = i from h).symm, rfl⟩⟩

theorem core_preimage_patch (i : Fin D.count) :
    D.core ⁻¹' (D.patch i '' Metric.ball (0 : ℂ) (D.r i)) =
      Subtype.val ⁻¹' ((D.e i).target ∩ (D.e i).symm ⁻¹' Metric.ball (0 : ℂ) (D.r i)) := by
  ext x
  constructor
  · rintro ⟨z, hz, he⟩
    have hr : ‖z‖ < D.r i := by simpa using hz
    obtain ⟨ha, hx⟩ := (D.patch_eq_core_iff i hr.le x).mp he
    have hs := D.band i z ha hr.le
    change x.val ∈ (D.e i).target ∧ (D.e i).symm x.val ∈ Metric.ball (0 : ℂ) (D.r i)
    rw [← hx, (D.e i).left_inv hs]
    exact ⟨(D.e i).map_source hs, hz⟩
  · rintro ⟨hx, hz⟩
    have hr : ‖(D.e i).symm x.val‖ < D.r i := by
      simpa only [Metric.mem_ball, dist_zero_right] using
        (show (D.e i).symm x.val ∈ Metric.ball (0 : ℂ) (D.r i) from hz)
    have he := (D.e i).right_inv hx
    refine ⟨_, hz, (D.patch_eq_core_iff i hr.le x).mpr ⟨?_, he⟩⟩
    exact (D.side i _ ((D.e i).map_target hx)).mp (he.symm ▸ x.property)

theorem isOpen_patch_image (i : Fin D.count) :
    IsOpen (D.patch i '' Metric.ball (0 : ℂ) (D.r i)) := by
  apply ClosedGluing.isOpen_of_preimages
  · rw [← show D.core = ClosedGluing.inl from rfl, D.core_preimage_patch]
    exact ((D.e i).symm.isOpen_inter_preimage Metric.isOpen_ball).preimage continuous_subtype_val
  · rw [← show D.caps = ClosedGluing.inr from rfl, D.cap_preimage_patch]
    exact (isOpen_discrete _).preimage continuous_fst

theorem patch_images_disjoint : Pairwise fun i j =>
    Disjoint (D.patch i '' Metric.ball (0 : ℂ) (D.r i))
      (D.patch j '' Metric.ball (0 : ℂ) (D.r j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro y hi hj
  have hy : y ∈ range D.core ∪ range D.caps := D.core_union_caps.symm ▸ mem_univ _
  rcases hy with ⟨x, rfl⟩ | ⟨p, rfl⟩
  · exact disjoint_left.mp (D.disjoint hij)
      ((D.core_preimage_patch i).subset (mem_preimage.mpr hi)).1
      ((D.core_preimage_patch j).subset (mem_preimage.mpr hj)).1
  · have ha : p.1 = i := (D.cap_preimage_patch i).subset (mem_preimage.mpr hi)
    have hb : p.1 = j := (D.cap_preimage_patch j).subset (mem_preimage.mpr hj)
    exact hij (ha.symm.trans hb)

variable [T2Space X]

theorem exists_cap_chart (i : Fin D.count) :
    ∃ b : OpenPartialHomeomorph ℂ D.Space,
      b.source = Metric.ball (0 : ℂ) (D.r i) ∧ EqOn b (D.patch i) b.source := by
  let := D.t2Space
  let C := Metric.closedBall (0 : ℂ) (D.r i)
  let : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hc : IsClosedEmbedding (C.domRestrict (D.patch i)) :=
    (continuousOn_iff_continuous_domRestrict.mp (D.patch_continuousOn i)).isClosedEmbedding
      (fun x y h => Subtype.ext (D.patch_injOn i x.property y.property h))
  let B := Metric.ball (0 : ℂ) (D.r i)
  let e : B → C := Set.inclusion Metric.ball_subset_closedBall
  have he : IsEmbedding e := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  have h : IsOpenEmbedding (B.domRestrict (D.patch i)) := by
    refine ⟨hc.isEmbedding.comp he, ?_⟩
    rw [range_domRestrict]
    exact D.isOpen_patch_image i
  obtain ⟨b, hb, ha⟩ := exists_open_chart_of_subtype Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self (zero_lt_one.trans (D.one_lt i))⟩ _ h
  exact ⟨b, hb, fun z hz => ha ⟨z, hb.subset hz⟩⟩

theorem exists_old_chart (hne : (interior K).Nonempty) :
    ∃ a : OpenPartialHomeomorph X D.Space, a.source = interior K ∧
      ∀ x : K, x.val ∈ interior K → a x.val = D.core x := by
  let e : interior K → K := Set.inclusion interior_subset
  have he : IsEmbedding e := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  have heq : range (D.core ∘ e) = (range D.caps)ᶜ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩ hc
      exact (D.core_mem_caps_iff_not_interior (e x)).mp hc x.property
    · intro h
      have hy : y ∈ range D.core ∪ range D.caps := D.core_union_caps.symm ▸ mem_univ _
      obtain ⟨x, rfl⟩ := hy.resolve_right h
      exact ⟨⟨x.val, not_not.mp (mt (D.core_mem_caps_iff_not_interior x).mpr h)⟩, rfl⟩
  have hi : IsOpenEmbedding (D.core ∘ e) :=
    ⟨D.isClosedEmbedding_core.isEmbedding.comp he, heq.symm ▸ D.isClosedEmbedding_caps.isClosed_range.isOpen_compl⟩
  obtain ⟨a, ha, h⟩ := exists_open_chart_of_subtype isOpen_interior hne _ hi
  exact ⟨a, ha, fun x hx => h ⟨x.val, hx⟩⟩

end RoundCoreCollars


end LowDimensionalTopology.Geometry.Surfaces
