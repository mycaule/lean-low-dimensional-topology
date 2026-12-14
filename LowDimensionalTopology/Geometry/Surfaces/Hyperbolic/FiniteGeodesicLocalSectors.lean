module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FiniteLineSectors
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteGeodesicComponents

/-! Finite local sectors for intersecting actual simple closed geodesics. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- Every original point has a neighborhood whose complement of a finite
geodesic graph is covered by finitely many projected bounded connected native
sectors. The original curves may intersect. -/
theorem HyperbolicSurfaceModel.finite_geodesic_local_lift_sectors
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Finset (Set X))
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (x : X) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∃ F : Finset (Set ℍ),
      (∀ S ∈ F, IsPreconnected S ∧ Bornology.IsBounded S ∧
        S ⊆ M.halfPlaneCover ⁻¹' (⋃₀ (L : Set (Set X)))ᶜ) ∧
      (⋃ S ∈ F, M.halfPlaneCover '' S) = W \ ⋃₀ (L : Set (Set X)) := by
  classical
  let := R.t2Space
  obtain ⟨u, hu⟩ := M.halfPlaneCover_surjective x
  obtain ⟨E, huE, hpE⟩ := M.halfPlaneCover_covering.isLocalHomeomorph u
  have hsingle (C : L) : ∃ O : Set ℍ, IsOpen O ∧ u ∈ O ∧
      ∃ B : Finset HalfPlaneLine,
        O ∩ M.halfPlaneCover ⁻¹' C.val = O ∩ (⋃ l ∈ (B : Set HalfPlaneLine), l.carrier) := by
    obtain ⟨q, hq, htrace⟩ := hgeo C.val C.property
    by_cases hxu : M.halfPlaneCover u ∈ C.val
    · obtain ⟨l, O, hO, huO, hlO, hlocal⟩ := q.trace_preimage_isolated_line hq u
        (htrace.symm ▸ hxu)
      refine ⟨O, hO, huO, {l}, ?_⟩
      rw [← htrace, hlocal]
      have hsingleton : (⋃ k ∈ (({l} : Finset HalfPlaneLine) : Set HalfPlaneLine), k.carrier) =
          l.carrier := by simp
      rw [hsingleton]
      exact (inter_eq_right.mpr hlO).symm
    · let O := M.halfPlaneCover ⁻¹' C.valᶜ
      have hC : IsClosed C.val := htrace ▸ q.isCompact_trace.isClosed
      refine ⟨O, hC.isOpen_compl.preimage M.halfPlaneCover_covering.continuous, hxu, ∅, ?_⟩
      ext w
      simp [O]
  choose O hO huO B hB using hsingle
  have hN : IsOpen (E.source ∩ ⋂ C : L, O C) :=
    E.open_source.inter (isOpen_iInter_of_finite hO)
  have huN : u ∈ E.source ∩ ⋂ C : L, O C := ⟨huE, mem_iInter.mpr huO⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hN.mem_nhds huN)
  let V := Finset.univ.biUnion B
  have htrace (w : ℍ) (hw : w ∈ Metric.ball u r) :
      w ∈ M.halfPlaneCover ⁻¹' ⋃₀ (L : Set (Set X)) ↔
        w ∈ ⋃ l ∈ (V : Set HalfPlaneLine), l.carrier := by
    have hwO (C : L) : w ∈ O C := mem_iInter.mp (hball hw).2 C
    constructor
    · intro hwL
      obtain ⟨C, hC, hwC⟩ := mem_sUnion.mp hwL
      let c : L := ⟨C, hC⟩
      have hwB := (Set.ext_iff.mp (hB c) w).mp ⟨hwO c, hwC⟩
      obtain ⟨l, hl, hwl⟩ := mem_iUnion₂.mp hwB.2
      exact mem_iUnion₂.mpr ⟨l, Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hl⟩, hwl⟩
    · intro hwV
      obtain ⟨l, hl, hwl⟩ := mem_iUnion₂.mp hwV
      obtain ⟨c, _hc, hlc⟩ := Finset.mem_biUnion.mp hl
      have hwC := (Set.ext_iff.mp (hB c) w).mpr
        ⟨hwO c, mem_iUnion₂.mpr ⟨l, hlc, hwl⟩⟩
      exact mem_sUnion.mpr ⟨c.val, c.property, hwC.2⟩
  obtain ⟨F, hF, hcover⟩ := finite_line_sectors_in_ball V u r
  have hcover' : (⋃ S ∈ F, S) = Metric.ball u r \
      M.halfPlaneCover ⁻¹' ⋃₀ (L : Set (Set X)) := by
    rw [hcover]
    ext w
    constructor
    · rintro ⟨hw, hn⟩
      exact ⟨hw, fun h => hn ((htrace w hw).mp h)⟩
    · rintro ⟨hw, hn⟩
      exact ⟨hw, fun h => hn ((htrace w hw).mpr h)⟩
  let W := E '' Metric.ball u r
  have hW : IsOpen W := E.isOpen_image_of_subset_source Metric.isOpen_ball
    (fun w hw => (hball hw).1)
  refine ⟨W, hW, ⟨u, Metric.mem_ball_self hr, (congrFun hpE u).symm.trans hu⟩, F, ?_, ?_⟩
  · intro S hS
    refine ⟨(hF S hS).2.1.isPreconnected, Metric.isBounded_ball.subset (hF S hS).2.2, ?_⟩
    intro w hw
    have hn := (hcover' ▸ mem_iUnion₂.mpr ⟨S, hS, hw⟩ :
      w ∈ Metric.ball u r \ M.halfPlaneCover ⁻¹' ⋃₀ (L : Set (Set X)))
    exact hn.2
  · ext y
    constructor
    · intro hy
      obtain ⟨S, hS, w, hw, rfl⟩ := mem_iUnion₂.mp hy
      have hw' := (hcover' ▸ mem_iUnion₂.mpr ⟨S, hS, hw⟩ :
        w ∈ Metric.ball u r \ M.halfPlaneCover ⁻¹' ⋃₀ (L : Set (Set X)))
      exact ⟨⟨w, hw'.1, (congrFun hpE w).symm⟩, hw'.2⟩
    · rintro ⟨⟨w, hw, hwy⟩, hyL⟩
      have hpw : M.halfPlaneCover w = y := (congrFun hpE w).trans hwy
      have hwL : w ∉ M.halfPlaneCover ⁻¹' ⋃₀ (L : Set (Set X)) := by
        simpa only [mem_preimage, hpw] using hyL
      have hwF : w ∈ ⋃ S ∈ F, S := hcover'.symm ▸
        (show w ∈ Metric.ball u r \ M.halfPlaneCover ⁻¹' ⋃₀ (L : Set (Set X)) from ⟨hw, hwL⟩)
      obtain ⟨S, hS, hwS⟩ := mem_iUnion₂.mp hwF
      exact mem_iUnion₂.mpr ⟨S, hS, w, hwS, hpw⟩

end LowDimensionalTopology.Geometry.Surfaces
