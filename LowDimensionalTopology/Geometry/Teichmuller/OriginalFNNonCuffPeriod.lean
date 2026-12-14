module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMulticutGapPants
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalOrderedMulticutCrossings
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeMulticutPeriodLength
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeMulticutClockMinimum
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicDeckLine
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.GeodesicDecompositionMaximality
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SimpleClosedGeodesicRepresentatives
public import LowDimensionalTopology.Geometry.Surfaces.EssentialSimpleCircleRangeClassUnconditional

/-! One actual non-cuff simple free class gives its original full geodesic
period, all labelled cuff crossings, and its globally simple complete axis. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ} {inc : OriginalFNCuffIncidence g}

def OriginalFNRealization.cuffFreeClasses (D : OriginalFNRealization M inc) :
    Set (EssentialSimpleFreeClass X) :=
  {a | ∃ (j : Fin (3 * g - 3)) (c : EssentialSimpleCircle X),
    range c.val = range (D.cuff j).curve ∧ c.freeClass = a}

theorem OriginalFNRealization.cuffFreeClasses_eq_range
    (D : OriginalFNRealization M inc) (c : Fin (3 * g - 3) → EssentialSimpleCircle X)
    (hc : ∀ j, range (c j).val = range (D.cuff j).curve) :
    D.cuffFreeClasses = range (fun j => (c j).freeClass) := by
  let := R.t2Space
  ext a
  constructor
  · rintro ⟨j, d, hd, hda⟩
    exact ⟨j, ((c j).freeClass_eq_of_range_eq d ((hc j).trans hd.symm)).trans hda⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, c j, hc j, rfl⟩

structure OriginalFNNonCuffPeriodData (D : OriginalFNRealization M inc) (a : EssentialSimpleFreeClass X) where
  geodesic : OriginalClosedGeodesic M
  simple : Function.Injective (geodesic.periodic.lift : AddCircle (1 : ℝ) → X)
  circle : EssentialSimpleCircle X
  circle_parameter : ∀ t : ℝ, circle.val (Circle.exp (2 * Real.pi * t)) = geodesic.curve t
  circle_trace : range circle.val = range geodesic.curve
  circle_class : circle.freeClass = a
  group : Subgroup Deck
  uniformization : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization group M.halfPlaneCover
  reference : Fin (3 * g - 3) → Deck
  reference_trace : ∀ j, M.halfPlaneCover '' range (fun u : ℝ => reference j • imaginaryAxisParam u) =
    range (D.cuff j).curve
  n : ℕ
  positive : 0 < n
  period : NativeMulticutCrossingPeriodData M.halfPlaneCover group
    (fun j => range (D.cuff j).curve) reference geodesic.toLoop geodesic.length.toReal n
  crossing_count : n = (range geodesic.curve ∩ ⋃ j, range (D.cuff j).curve).ncard
  line : HalfPlaneLine
  clock_range : range period.clock = line.carrier
  line_trace : M.halfPlaneCover '' line.carrier ⊆ range geodesic.curve

set_option backward.isDefEq.respectTransparency false in
theorem OriginalFNRealization.exists_nonCuff_period_data (D : OriginalFNRealization M inc)
    (a : EssentialSimpleFreeClass X) (ha : a ∉ D.cuffFreeClasses) :
    Nonempty (OriginalFNNonCuffPeriodData D a) := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  let := R.compactSpace
  obtain ⟨c₀, hc₀⟩ := Quotient.exists_rep a
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hAcov, _hAH, hA, htA, hsA, hprim⟩ :=
    exists_hyperbolic_simple_primitive_cover_of_essentialCircle hp c₀
  obtain ⟨q, hqcov, hq⟩ := M.exists_original_simple_closed_geodesic_of_simple_primitive_deck
    hp A hAΓ hA htA hsA hprim
  have hfree : LiZhongQC.FreelyHomotopic (circleRepresentativeLoop c₀.val) q.toLoop :=
    LiZhongQC.s30a_fh_of_conj hp hAΓ Γ.one_mem (κ := 1) (fun z => by simp) hAcov hqcov
  obtain ⟨c, hcparam, hctrace, hcfree⟩ := q.exists_essentialSimpleCircle_parameter hq
  have hclass : c.freeClass = a := by
    apply Eq.trans _ hc₀
    exact (c.freeClass_eq_iff c₀).mpr (Or.inl ((circleRepresentativeLoop_freelyHomotopic_iff _ _).mp
      (LiZhongQC.s30b_fh_trans hcfree (LiZhongQC.s30b_fh_symm hfree))))
  have hne (j : Fin (3 * g - 3)) : range q.curve ≠ range (D.cuff j).curve := by
    intro he
    exact ha ⟨j, c, hctrace.trans he, hclass⟩
  have hcross : (range q.curve ∩ ⋃ j, range (D.cuff j).curve).Nonempty := by
    by_contra hn
    apply D.decomposing.not_simple_closed_geodesic_subset_complement q hq
    intro x hx
    rintro ⟨C, ⟨j, rfl⟩, hj⟩
    exact hn ⟨x, hx, mem_iUnion.mpr ⟨j, hj⟩⟩
  have hdis : Pairwise (fun j k => Disjoint (range (D.cuff j).curve) (range (D.cuff k).curve)) := by
    intro j k hjk
    exact D.decomposing.pairwise_disjoint (mem_range_self j) (mem_range_self k) (D.distinct.ne hjk)
  obtain ⟨reference, n, href, hn, hncount, ⟨d⟩⟩ :=
    exists_original_multicut_crossing_period M D.cuff D.simple hdis q hq hne hcross hp
  obtain ⟨hD, htD, _hlen⟩ := d.source_hyperbolic_and_length R hp
  let L := hHyperbolicAxis d.deck hD htD
  have hclock : range d.clock = L.carrier :=
    (equivariant_hGeodesic_axis_and_period d.deck hD htD d.geodesic q.length.toReal d.equivariance).1
  have htrace : M.halfPlaneCover '' L.carrier ⊆ range q.curve :=
    (q.trace_eq_axis_image_of_covers hp d.deck d.deck_mem hD htD d.covers).symm.subset
  exact ⟨⟨q, hq, c, hcparam, hctrace, hclass, Γ, hp, reference, href,
    n, hn, d, hncount, L, hclock, htrace⟩⟩

namespace OriginalFNNonCuffPeriodData

variable {D : OriginalFNRealization M inc} {a : EssentialSimpleFreeClass X}
    (P : OriginalFNNonCuffPeriodData D a)

def leftLine (i : Fin P.n) : HalfPlaneLine := (HalfPlaneLine.vertical 0).realGLMap
  (Matrix.SpecialLinearGroup.mapGL ℝ (P.period.normalizer i.castSucc))

def rightLine (i : Fin P.n) : HalfPlaneLine := (HalfPlaneLine.vertical 0).realGLMap
  (Matrix.SpecialLinearGroup.mapGL ℝ (P.period.normalizer i.succ))

theorem bordering_lines_frontier (i : Fin P.n) :
    (P.leftLine i).carrier ⊆ frontier (P.period.liftedGapPiece i) ∧
      (P.rightLine i).carrier ⊆ frontier (P.period.liftedGapPiece i) := by
  have hdis : Pairwise (fun j k => Disjoint (range (D.cuff j).curve) (range (D.cuff k).curve)) := by
    intro j k hjk
    exact D.decomposing.pairwise_disjoint (mem_range_self j) (mem_range_self k) (D.distinct.ne hjk)
  have h := P.period.bordering_lines_subset_gap_frontier hdis (fun j => ⟨D.cuff j, D.simple j, rfl⟩) i
  simpa only [leftLine, rightLine, translated_imaginaryAxisParam_range] using h

theorem line_deck_simple (A : Deck)
    (hA : ∀ z : ℍ, M.halfPlaneCover (A • z) = M.halfPlaneCover z) :
    Disjoint P.line.carrier ((A • · : ℍ → ℍ) '' P.line.carrier) ∨
      (A • · : ℍ → ℍ) '' P.line.carrier = P.line.carrier :=
  P.geodesic.complete_lift_line_deck_simple P.simple P.line P.line_trace A hA

theorem periodClockCost_isLeast :
    IsLeast (range (P.period.periodClockCost P.positive)) P.geodesic.length.toReal :=
  P.period.periodClockCost_isLeast P.positive

end OriginalFNNonCuffPeriodData
end LowDimensionalTopology.Geometry.Teichmuller
