module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryLifts
public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.NativeHalfPlaneComponents

/-! Genuine local boundary charts for the original pants. Every original
boundary lift has a neighborhood containing only its actual geodesic line.
Within a convex ball, its two real sides have connected intersections with
the given original open pants. No intrinsic boundary census is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane RealInnerProductSpace

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X)

/-- Every original boundary point has an actual open lifted strip whose
only lifted boundary is one entire genuine geodesic line. -/
theorem IsHyperbolicPairOfPants.halfPlane_frontier_isolated_line
    (hP : IsHyperbolicPairOfPants M P) (u : ℍ) (hu : M.halfPlaneCover u ∈ frontier P) :
    ∃ (L : HalfPlaneLine) (O : Set ℍ), IsOpen O ∧ u ∈ O ∧
      L.carrier ⊆ O ∧ O ∩ M.halfPlaneCover ⁻¹' frontier P = L.carrier := by
  obtain ⟨q, hq, htrace⟩ := hP.2.2.2 (M.halfPlaneCover u) hu
  obtain ⟨A, hA, ht, _hdeck, _hcov, haxis, hNo, hLN, hN⟩ :=
    hP.exists_boundary_canonical_strip q hq hu htrace
  have huq : M.halfPlaneCover u ∈ range q.curve := htrace.symm ▸ mem_connectedComponentIn hu
  exact M.transport_isolated_covering_line (range q.curve) (frontier P)
    (hHyperbolicAxis A hA ht) haxis (hCanonicalRegion A) hNo hLN hN u huq

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Hyperbolic

private theorem preconnected_inter_open_of_avoids_frontier
    {Y : Type*} [TopologicalSpace Y] {S V : Set Y}
    (hS : IsPreconnected S) (hV : IsOpen V) (havoid : Disjoint S (frontier V)) :
    IsPreconnected (S ∩ V) := by
  have hcover : S ⊆ V ∪ (closure V)ᶜ := by
    intro y hy
    by_cases hyV : y ∈ V
    · exact Or.inl hyV
    · refine Or.inr fun hycl => Set.disjoint_left.mp havoid hy ?_
      rw [hV.frontier_eq]
      exact ⟨hycl, hyV⟩
  rcases IsPreconnected.subset_or_subset hV isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hcover hS with h | h
  · rwa [inter_eq_left.mpr h]
  · have he : S ∩ V = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact h hy.1 (subset_closure hy.2)
    rw [he]
    exact isPreconnected_empty

/-- A native convex region cut by one true frontier geodesic meets the
original open set in at most two connected pieces, the actual two sides. -/
theorem native_convex_region_two_boundary_pieces
    (V B : Set ℍ) (hVo : IsOpen V) (hB : HConvex B) (L : HalfPlaneLine)
    (hfront : B ∩ frontier V = B ∩ L.carrier) :
    ∃ S T : Set ℍ, IsPreconnected S ∧ IsPreconnected T ∧ S ∪ T = V ∩ B := by
  obtain ⟨m, t, _hm, hline⟩ := L.klein_affine_equation
  let S := B ∩ {w : ℍ | inner ℝ m (halfPlaneKleinCoordinate w) < t}
  let T := B ∩ {w : ℍ | t < inner ℝ m (halfPlaneKleinCoordinate w)}
  have hS : IsPreconnected S := by
    by_cases hne : S.Nonempty
    · obtain ⟨u, huB, hu⟩ := hne
      have he := native_open_halfPlane_eq_lt L m t hline u hu
      have huL : u ∉ L.carrier := fun h => hu.ne ((hline u).mp h)
      have hc : HConvex S := by
        change HConvex (B ∩ _)
        rw [← he]
        intro x hx y hy w hw
        exact ⟨hB x hx.1 y hy.1 hw, openHHalfPlane_hConvex L u huL x hx.2 y hy.2 hw⟩
      exact hc.isPreconnected
    · rw [not_nonempty_iff_eq_empty.mp hne]
      exact isPreconnected_empty
  have hT : IsPreconnected T := by
    by_cases hne : T.Nonempty
    · obtain ⟨u, huB, hu⟩ := hne
      have he := native_open_halfPlane_eq_gt L m t hline u hu
      have huL : u ∉ L.carrier := fun h => hu.ne' ((hline u).mp h)
      have hc : HConvex T := by
        change HConvex (B ∩ _)
        rw [← he]
        intro x hx y hy w hw
        exact ⟨hB x hx.1 y hy.1 hw, openHHalfPlane_hConvex L u huL x hx.2 y hy.2 hw⟩
      exact hc.isPreconnected
    · rw [not_nonempty_iff_eq_empty.mp hne]
      exact isPreconnected_empty
  have hSavoid : Disjoint S (frontier V) := by
    apply Set.disjoint_left.mpr
    intro w hw hwF
    have hwL : w ∈ L.carrier := (hfront ▸ (show w ∈ B ∩ frontier V from ⟨hw.1, hwF⟩)).2
    exact hw.2.ne ((hline w).mp hwL)
  have hTavoid : Disjoint T (frontier V) := by
    apply Set.disjoint_left.mpr
    intro w hw hwF
    have hwL : w ∈ L.carrier := (hfront ▸ (show w ∈ B ∩ frontier V from ⟨hw.1, hwF⟩)).2
    exact hw.2.ne' ((hline w).mp hwL)
  refine ⟨S ∩ V, T ∩ V, preconnected_inter_open_of_avoids_frontier hS hVo hSavoid,
    preconnected_inter_open_of_avoids_frontier hT hVo hTavoid, ?_⟩
  ext w
  constructor
  · rintro (hw | hw)
    · exact ⟨hw.2, hw.1.1⟩
    · exact ⟨hw.2, hw.1.1⟩
  · rintro ⟨hwV, hwB⟩
    have hwL : w ∉ L.carrier := by
      intro hwL
      have hwF : w ∈ frontier V :=
        (hfront.symm ▸ (show w ∈ B ∩ L.carrier from ⟨hwB, hwL⟩)).2
      rw [hVo.frontier_eq] at hwF
      exact hwF.2 hwV
    have hne : inner ℝ m (halfPlaneKleinCoordinate w) ≠ t := fun h => hwL ((hline w).mpr h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl ⟨⟨hwB, h⟩, hwV⟩
    · exact Or.inr ⟨⟨hwB, h⟩, hwV⟩

end LowDimensionalTopology.Geometry.Hyperbolic

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- Every actual point over the compact original pants closure has an
injective native ball whose original pants part is the union of at most
two connected pieces. The ball's closed native enlargement is compact. -/
theorem IsHyperbolicPairOfPants.exists_halfPlane_ball_two_pieces
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (hP : IsHyperbolicPairOfPants M P)
    (u : ℍ) (hu : M.halfPlaneCover u ∈ closure P) :
    ∃ r : ℝ, 0 < r ∧ Set.InjOn M.halfPlaneCover (Metric.ball u r) ∧
      IsCompact (Metric.closedBall u r) ∧
      ∃ S T : Set ℍ, IsPreconnected S ∧ IsPreconnected T ∧
        S ∪ T = (M.halfPlaneCover ⁻¹' P) ∩ Metric.ball u r := by
  obtain ⟨e, hue, he⟩ := M.halfPlaneCover_covering.isLocalHomeomorph u
  have hVo : IsOpen (M.halfPlaneCover ⁻¹' P) := hP.1.preimage M.halfPlaneCover_covering.continuous
  by_cases huP : M.halfPlaneCover u ∈ P
  · obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
      ((hVo.inter e.open_source).mem_nhds ⟨huP, hue⟩)
    refine ⟨r, hr, ?_, isCompact_closedBall u r, Metric.ball u r, ∅,
      (hConvex_metric_ball u r).isPreconnected, isPreconnected_empty, ?_⟩
    · intro v hv w hw hvw
      apply e.injOn (hsub hv).2 (hsub hw).2
      rwa [he] at hvw
    · rw [union_empty, inter_eq_right.mpr (fun _ hw => (hsub hw).1)]
  · have huf : M.halfPlaneCover u ∈ frontier P := by
      rw [hP.1.frontier_eq]
      exact ⟨hu, huP⟩
    obtain ⟨L, O, hO, huO, _hLO, hOF⟩ := hP.halfPlane_frontier_isolated_line M P u huf
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
      ((hO.inter e.open_source).mem_nhds ⟨huO, hue⟩)
    have hshape : Metric.ball u r ∩ frontier (M.halfPlaneCover ⁻¹' P) =
        Metric.ball u r ∩ L.carrier := by
      rw [← M.halfPlaneCover_covering.isOpenMap.preimage_frontier_eq_frontier_preimage
        M.halfPlaneCover_covering.continuous P]
      ext w
      constructor
      · intro hw
        exact ⟨hw.1, hOF ▸ (show w ∈ O ∩ M.halfPlaneCover ⁻¹' frontier P from
          ⟨(hsub hw.1).1, hw.2⟩)⟩
      · intro hw
        exact ⟨hw.1, (hOF.symm ▸ hw.2).2⟩
    obtain ⟨S, T, hS, hT, hST⟩ := native_convex_region_two_boundary_pieces
      (M.halfPlaneCover ⁻¹' P) (Metric.ball u r) hVo (hConvex_metric_ball u r) L hshape
    refine ⟨r, hr, ?_, isCompact_closedBall u r, S, T, hS, hT, hST⟩
    intro v hv w hw hvw
    apply e.injOn (hsub hv).2 (hsub hw).2
    rwa [he] at hvw

end LowDimensionalTopology.Geometry.Surfaces
