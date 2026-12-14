module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter07.ModelCollapse
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter08.CountableProjectiveReturns

/-! # Two projection centers and their exceptional common carriers -/

@[expose] public section
noncomputable section

open Set Filter Function Metric
open scoped UpperHalfPlane Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.Assembly

open Hyperbolic Surfaces ArcReturn Envelope

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}

theorem lift_carrier_at (S : HyperbolicSurfaceModel R) (L : HalfPlaneLine) {a : ℍ}
    (ha : S.halfPlaneCover a ∈ projectedCarrier S.halfPlaneCover L) :
    ∃ N : HalfPlaneLine, a ∈ N.carrier ∧
      projectedCarrier S.halfPlaneCover N = projectedCarrier S.halfPlaneCover L := by
  obtain ⟨v,hv,he⟩ := ha
  obtain ⟨g,hg⟩ := (S.halfPlaneCover_eq_iff_exists_deck v a).mp he
  obtain ⟨N,hN⟩ := Hyperbolic.Isometry.halfPlane_image_hLine (isometry_smul ℍ g.val) L
  exact ⟨N, hN ▸ ⟨v,hv,hg⟩, (model_projectedCarrier_eq_iff_exists_deck S N L).mpr ⟨g,hN⟩⟩

theorem deck_occurrence (S : HyperbolicSurfaceModel R) (L : HalfPlaneLine) {a : ℍ}
    (ha : S.halfPlaneCover a ∈ projectedCarrier S.halfPlaneCover L) :
    ∃ g : S.halfPlaneDeckGroup, g • a ∈ L.carrier := by
  obtain ⟨v,hv,he⟩ := ha
  obtain ⟨g,hg⟩ := (S.halfPlaneCover_eq_iff_exists_deck a v).mp he.symm
  exact ⟨g,hg.symm ▸ hv⟩

def commonLines (S : HyperbolicSurfaceModel R) (a b : ℍ) : Set HalfPlaneLine :=
  {L | S.halfPlaneCover a ∈ projectedCarrier S.halfPlaneCover L ∧
    S.halfPlaneCover b ∈ projectedCarrier S.halfPlaneCover L}

theorem countable_commonLines (S : HyperbolicSurfaceModel R) {a b : ℍ}
    (hab : S.halfPlaneCover a ≠ S.halfPlaneCover b) : (commonLines S a b).Countable := by
  classical
  let : Countable S.halfPlaneDeckGroup := S.halfPlaneDeckGroup_countable
  have hn (g : S.halfPlaneDeckGroup) : a ≠ g • b := by
    intro h
    exact hab ((congrArg S.halfPlaneCover h).trans ((S.mem_halfPlaneDeckGroup g.val).mp g.property b))
  choose L ha hb using fun g : S.halfPlaneDeckGroup => exists_halfPlaneLine_through a (g • b) (hn g)
  apply (countable_iUnion (fun g => countable_native_lifts S (L g))).mono
  intro N hN
  obtain ⟨M,haM,heM⟩ := lift_carrier_at S N hN.1
  obtain ⟨g,hg⟩ := deck_occurrence S M (heM.symm ▸ hN.2)
  have hel := M.eq_of_two_points (L g) (hn g) haM hg (ha g) (hb g)
  exact mem_iUnion.mpr ⟨g, heM.symm.trans (congrArg (projectedCarrier S.halfPlaneCover) hel)⟩

def lineUnion (C : Set HalfPlaneLine) : Set Point :=
  ⋃ N ∈ C, line (affine_of_native N).choose

theorem mem_lineUnion {C : Set HalfPlaneLine} {N : HalfPlaneLine} (hN : N ∈ C) {z : ℍ}
    (hz : z ∈ N.carrier) : kleinPoint z ∈ lineUnion C :=
  mem_iUnion₂.mpr ⟨N,hN,((affine_of_native N).choose_spec z).mp hz⟩

theorem meagre_lineUnion {C : Set HalfPlaneLine} (hc : C.Countable) : IsMeagre (lineUnion C) :=
  isMeagre_biUnion hc fun N _ => Collapse.meagre_line (affine_of_native N).choose

theorem centers_off_carrier (S : HyperbolicSurfaceModel R) (L : HalfPlaneLine) :
    ∃ a b : ℍ, S.halfPlaneCover a ∉ projectedCarrier S.halfPlaneCover L ∧
      S.halfPlaneCover b ∉ projectedCarrier S.halfPlaneCover L ∧ S.halfPlaneCover a ≠ S.halfPlaneCover b := by
  let : Countable S.halfPlaneDeckGroup := S.halfPlaneDeckGroup_countable
  let C := {N : HalfPlaneLine | projectedCarrier S.halfPlaneCover N = projectedCarrier S.halfPlaneCover L}
  have hC : IsMeagre (lineUnion C) := meagre_lineUnion (countable_native_lifts S L)
  have happly {z : ℍ} (hz : kleinPoint z ∉ lineUnion C) :
      S.halfPlaneCover z ∉ projectedCarrier S.halfPlaneCover L := by
    intro h
    obtain ⟨N,hzN,hN⟩ := lift_carrier_at S L h
    exact hz (mem_lineUnion hN hzN)
  have choosePoint {B : Set Point} (hm : IsMeagre B) : ∃ z : ℍ, kleinPoint z ∉ B := by
    obtain ⟨_, ⟨z,rfl⟩, hz⟩ := (dense_of_mem_residual
      (show Bᶜ ∈ residual Point from hm)).inter_open_nonempty kleinDisc open_kleinDisc (range_nonempty _)
    exact ⟨z,hz⟩
  obtain ⟨a,ha⟩ := choosePoint hC
  let F := S.halfPlaneCover ⁻¹' {S.halfPlaneCover a}
  have hF : F.Countable := projectionFiber_countable S.halfPlaneCover_eq_iff_exists_deck _
  let V := ⋃ z ∈ F, line (.inl (kleinPoint z).1)
  have hV : IsMeagre V := isMeagre_biUnion hF fun z _ => Collapse.meagre_line _
  obtain ⟨b,hb⟩ := choosePoint (hC.union hV)
  refine ⟨a,b,happly ha,happly (fun h => hb (Or.inl h)),?_⟩
  intro he
  exact hb (Or.inr (mem_iUnion₂.mpr ⟨b,he.symm,(kleinPoint b).2,Prod.ext rfl rfl⟩))

abbrev sourceColumn {L : HalfPlaneLine} (c : NativeLineChart L) (a : ℍ) : Plane →ₗ[ℝ] Plane :=
  centralProjection c.ell (pointColumn a)

theorem projection_at_arc {L : HalfPlaneLine} (c : NativeLineChart L) (a : ℍ)
    {z : ℍ} (hz : z ∈ L.carrier) : sourceColumn c a (pointColumn z) = c.ell (pointColumn a) • pointColumn z := by
  rw [sourceColumn, centralProjection_apply, (c.carrier z).mp hz, zero_smul, sub_zero]

theorem continuous_pointColumn : Continuous (fun z : ℍ => pointColumn z) := by
  have hk := isOpenEmbedding_halfPlaneKleinCoordinate.continuous
  apply continuous_pi
  intro i
  fin_cases i
  · exact Complex.continuous_re.comp hk
  · exact Complex.continuous_im.comp hk
  · exact continuous_const

theorem projection_disc (S : HyperbolicSurfaceModel R) {L : HalfPlaneLine} (c : NativeLineChart L)
    {a b z₀ : ℍ} (ha : a ∉ L.carrier) (hb : b ∉ L.carrier) (hz : z₀ ∈ L.carrier)
    {O : Set ℍ} (ho : IsOpen O) (hzO : z₀ ∈ O) :
    ∃ d : ℝ, 0 < d ∧ ball (halfPlaneKleinCoordinate z₀) d ⊆ ball 0 1 ∧
      InjOn S.halfPlaneCover (halfPlaneKleinCoordinate ⁻¹' ball (halfPlaneKleinCoordinate z₀) d) ∧
      ∀ z, halfPlaneKleinCoordinate z ∈ ball (halfPlaneKleinCoordinate z₀) d →
        sourceColumn c a (pointColumn z) ∈ finiteOver (halfPlaneKleinCoordinate '' O) ∧
        sourceColumn c b (pointColumn z) ∈ finiteOver (halfPlaneKleinCoordinate '' O) := by
  let V := halfPlaneKleinCoordinate '' O
  have hV := isOpenEmbedding_halfPlaneKleinCoordinate.isOpenMap O ho
  let D (u : ℍ) := (fun z => sourceColumn c u (pointColumn z)) ⁻¹' finiteOver V
  have hD (u : ℍ) : IsOpen (D u) := (isOpen_finiteOver hV).preimage
    ((sourceColumn c u).continuous_of_finiteDimensional.comp continuous_pointColumn)
  have hmem (u : ℍ) (hu : u ∉ L.carrier) : z₀ ∈ D u := by
    change sourceColumn c u (pointColumn z₀) ∈ finiteOver V
    rw [projection_at_arc c u hz]
    exact finiteOver_smul (finiteOver_lift (mem_image_of_mem _ hzO)) (fun h => hu ((c.carrier u).mpr h))
  obtain ⟨d,hd,hs,hpre,hi⟩ := exists_embedded_klein_ball S z₀ ((hD a).inter (hD b)) ⟨hmem a ha,hmem b hb⟩
  exact ⟨d,hd,hs,hi,fun _ h => hpre h⟩

theorem projection_on_connector {L : HalfPlaneLine} (c : NativeLineChart L) {a z : ℍ} {O : Set ℍ}
    (hf : sourceColumn c a (pointColumn z) ∈ finiteOver (halfPlaneKleinCoordinate '' O)) :
    let u := nativePoint (sourceColumn c a (pointColumn z))
    u ∈ L.carrier ∩ O ∧ ∃ N : HalfPlaneLine, a ∈ N.carrier ∧ z ∈ N.carrier ∧ u ∈ N.carrier := by
  let v := sourceColumn c a (pointColumn z)
  let u := nativePoint v
  have hD : halfPlaneKleinCoordinate '' O ⊆ ball 0 1 := by
    rw [← range_halfPlaneKleinCoordinate]
    exact image_subset_range _ _
  have hv : v = v 2 • pointColumn u := finite_column hD hf
  have huO : u ∈ O := halfPlaneKleinCoordinate_injective.mem_set_image.mp
    ((nativePoint_klein hD hf).symm ▸ hf.2)
  have hvL : c.ell v = 0 := centralProjection_mem_ker _ _ _
  rw [hv, map_smul, smul_eq_mul] at hvL
  have huL := (c.carrier u).mpr ((mul_eq_zero.mp hvL).resolve_left hf.1)
  have haz : a ≠ z := by
    rintro rfl
    apply hf.1
    change (centralProjection c.ell (pointColumn a) (pointColumn a)) 2 = 0
    rw [centralProjection_apply, sub_self, Pi.zero_apply]
  obtain ⟨N,ha,hz⟩ := exists_halfPlaneLine_through a z haz
  obtain ⟨P,_,hP⟩ := exists_kleinLinePlane N
  have hvm : v ∈ P := P.sub_mem (P.smul_mem _ ((hP _).mp hz)) (P.smul_mem _ ((hP _).mp ha))
  exact ⟨⟨huL,huO⟩,N,ha,hz,(hP u).mpr ((P.smul_mem_iff hf.1).mp (hv ▸ hvm))⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity.Assembly
