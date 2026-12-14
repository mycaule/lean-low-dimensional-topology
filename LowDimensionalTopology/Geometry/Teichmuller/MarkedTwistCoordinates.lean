/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MarkedTwistFamily
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedLengthSpectrum
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalOrderedGeodesicCrossings
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.MaximalFillingIntersection
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalHyperbolicLoopEssentiality

/-! Simultaneous reduction of every length coordinate to its original crossing period. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation Hyperbolic Fuchsian MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open AngularTwist
local notation "Deck" => SL(2, ℝ)

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)

variable {M : HyperbolicSurfaceModel R.toRiemannSurface}
variable (q : OriginalClosedGeodesic M)
variable (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
variable {Γ : Subgroup Deck}
variable (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover)
variable (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
variable (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
variable (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
variable (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hgenus)

local notation "A₀" => EssentialSimpleFreeClass X
local notation "ι" => geometricIntersectionNumber R hg hgenus hGeom

include hq in
theorem markedLengthSpectrum_eq_of_simple_trace
    (c : EssentialSimpleCircle X) (hc : range c.val = range q.curve)
    (x : TeichmullerSpace.{0, 0} R) :
    (markedLengthSpectrum R hg hgenus x c.freeClass : ℝ) =
      markedGeodesicLength R hg hgenus q.toLoop x := by
  let := R.t2Space
  let := R.compactSpace
  obtain ⟨d, _, hd, hfree⟩ := q.exists_essentialSimpleCircle_parameter hq
  rw [c.freeClass_eq_of_range_eq d (hc.trans hd.symm), markedLengthSpectrum_apply]
  refine Quotient.inductionOn x ?_
  intro m
  exact congrArg ENNReal.toReal (LiZhongQC.s30b_fhl_congr _
    (LiZhongQC.s30b_fh_map m.markingMap.continuous hfree))

include hq hp hAΓ hcov hQA in
/-- All coordinates come from one actual marked path. A coordinate either stays
constant with zero geometric intersection, or is the deformed translation length
of one full period having exactly the geometric number of crossings. -/
theorem exists_marked_twist_coordinates (c : EssentialSimpleCircle X) (hc : range c.val = range q.curve) :
    let p := LiZhongQC.adjustProjection M.halfPlaneCover Q
    let G := LiZhongQC.conjGroup Γ Q
    ∃ (T : ℝ → TeichmullerSpace.{0, 0} R) (F : ℝ → (ℍ ≃ₜ ℍ)),
      (∀ t, IsAngularPlaneLift p s hs t (F t)) ∧
      ∀ b : A₀,
        (ι c.freeClass b = 0 ∧ ∃ L : ℝ, ∀ t, (markedLengthSpectrum R hg hgenus (T t) b : ℝ) = L) ∨
        (0 < ι c.freeClass b ∧
          ∃ (β : LiZhongQC.Loop X) (d : ℝ)
            (D : NativeCrossingPeriodData p G (range q.curve) β d (ι c.freeClass b)),
            ∀ t, ∃ E : Deck, (∀ z : ℍ, F t (D.deck • z) = E • F t z) ∧
              (markedLengthSpectrum R hg hgenus (T t) b : ℝ) = LiZhongQC.translationLength E) := by
  let := R.t2Space
  let := R.compactSpace
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨T, F, hF, hcore, hoff, hlen⟩ := exists_marked_twist_family R
    (Nat.lt_of_succ_le hg) hgenus q hq hp A Q s hs hAΓ hcov hQA
  refine ⟨T, F, hF, ?_⟩
  intro b
  obtain ⟨r, d, hr, hd, rfl⟩ := choose_simple_representative R hg hgenus M b
  by_cases he : range q.curve = range r.curve
  · left
    rw [← c.freeClass_eq_of_range_eq d (hc.trans (he.trans hd.symm))]
    exact ⟨geometricIntersectionNumber_self R hg hgenus hGeom _, q.length.toReal,
      fun t => (markedLengthSpectrum_eq_of_simple_trace R hg hgenus q hq c hc (T t)).trans (hcore t)⟩
  have hn := q.intersection_ncard_eq_geometricIntersectionNumber R hg hgenus hGeom r hq hr he c d hc hd
  have hcoord := markedLengthSpectrum_eq_of_simple_trace R hg hgenus r hr d hd
  by_cases hzero : ι c.freeClass d.freeClass = 0
  · have hdis : Disjoint (range q.curve) (range r.curve) :=
      disjoint_iff_inter_eq_empty.mpr
        ((Set.ncard_eq_zero (q.finite_inter_of_trace_ne r he)).mp (hn.trans hzero))
    exact Or.inl ⟨hzero, r.length.toReal, fun t => (hcoord (T t)).trans (hoff r hr hdis t)⟩
  right
  obtain ⟨n, rfl', ⟨D⟩⟩ := exists_original_ordered_geodesic_crossings R hg hgenus hGeom M
    hp Q q r hq hr he c d hc hd (q.trace_eq_normalized_vertical_image hp A Q s hs hAΓ hcov hQA)
  subst n
  refine ⟨Nat.pos_of_ne_zero hzero, r.toLoop, r.length.toReal, D, ?_⟩
  intro t
  obtain ⟨E, hE, hElen⟩ := hlen r.toLoop r.not_nullHomotopic_of_actual_cover
    D.deck D.deck_mem D.covers t
  exact ⟨E, hE, (hcoord (T t)).trans hElen⟩

end LowDimensionalTopology.Geometry.Teichmuller
