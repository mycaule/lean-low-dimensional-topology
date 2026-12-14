/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffTraceLocalIsometryTransport
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularReflectedOriginalGeodesics

/-! A real SL square on just one complete covering cuff constructs its
actual original target geodesic with the SAME whole source clock. Every
BV prefix and full period is retained. Equality with a specified simple
target trace then gives its full length in either possible orientation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane unitInterval MatrixGroups
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : RiemannSurface X} {S : RiemannSurface Y}
  {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}

/-- A native isometry on a whole cuff lift constructs the actual target
geodesic with its literal full clock, embedded period circle, entire trace,
all BV prefixes and full original length. No target-clock input is used. -/
theorem OriginalClosedGeodesic.exists_simple_image_of_trace_covering_realSL
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (L : HalfPlaneLine) (haxis : range q.curve = M.halfPlaneCover '' L.carrier)
    (A : SL(2, ℝ)) (F : C(range q.curve, Y)) (hF : Function.Injective F)
    (hcover : ∀ z (hz : z ∈ L.carrier), N.halfPlaneCover (A • z) =
      F ⟨M.halfPlaneCover z, haxis.symm ▸ ⟨z, hz, rfl⟩⟩) :
    ∃ u : OriginalClosedGeodesic N,
      (∀ t : ℝ, u.curve t = originalCuffTraceCurve q F t) ∧
      Function.Injective (u.periodic.lift : AddCircle (1 : ℝ) → Y) ∧
      range u.curve = range F ∧
      (∀ r : I, N.rectifiableCurveLength (originalCuffPrefixPiece u r) =
        M.rectifiableCurveLength (originalCuffPrefixPiece q r)) ∧ u.length = q.length := by
  obtain ⟨γ, κ, hγ, hγrange, hκc, hκm, hproj, _hκperiod⟩ :=
    q.exists_arclength_coordinate_on_covering_line hq L haxis
  let δ : ℝ → ℍ := fun t => A • γ t
  have hδ : IsHGeodesicParam δ := by
    obtain ⟨J, hJ⟩ := exists_halfPlaneLine_of_isHLine hγ.2
    obtain ⟨K, hK⟩ := LowDimensionalTopology.Geometry.Hyperbolic.Isometry.halfPlane_image_hLine
      (hSLIsometry A).isometry J
    refine ⟨(hSLIsometry A).isometry.comp hγ.1, ?_⟩
    have he : range δ = K.carrier := by
      change range ((hSLIsometry A : ℍ → ℍ) ∘ γ) = _
      rw [range_comp, ← hJ, hK]
    exact he.symm ▸ K.isHLine
  have hpoint (t : ℝ) : N.halfPlaneCover (δ (κ t)) = originalCuffTraceCurve q F t := by
    have hγL : γ (κ t) ∈ L.carrier := hγrange ▸ mem_range_self (κ t)
    exact (hcover (γ (κ t)) hγL).trans (congrArg F (Subtype.ext (hproj t)))
  let u : OriginalClosedGeodesic N :=
    { curve := fun t => N.halfPlaneCover (δ (κ t))
      locallyMinimizing := N.original_locallyMinimizingArc_projected_monotone_geodesic hδ hκc hκm
      periodic := by
        intro t
        change N.halfPlaneCover (δ (κ (t + 1))) = N.halfPlaneCover (δ (κ t))
        rw [hpoint, hpoint]
        exact originalCuffTraceCurve_periodic q F t }
  have hupoint (t : ℝ) : u.curve t = originalCuffTraceCurve q F t := hpoint t
  have hu : Function.Injective (u.periodic.lift : AddCircle (1 : ℝ) → Y) := by
    intro a b hab
    induction a using QuotientAddGroup.induction_on with
    | H a =>
      induction b using QuotientAddGroup.induction_on with
      | H b =>
        apply hq
        change q.curve a = q.curve b
        have he : originalCuffTraceCurve q F a = originalCuffTraceCurve q F b :=
          (hupoint a).symm.trans (hab.trans (hupoint b))
        exact congrArg Subtype.val (hF he)
  have htrace : range u.curve = range F := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨⟨q.curve t, mem_range_self t⟩, (hupoint t).symm⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨t, ht⟩ := c.property
      exact ⟨t, (hupoint t).trans (congrArg F (Subtype.ext ht))⟩
  have hprefix (r : I) : N.rectifiableCurveLength (originalCuffPrefixPiece u r) =
      M.rectifiableCurveLength (originalCuffPrefixPiece q r) := by
    rw [originalCuffPrefixPiece_length_of_arclength_coordinate u hδ hκc hκm (fun _ => rfl),
      originalCuffPrefixPiece_length_of_arclength_coordinate q hγ hκc hκm hproj]
  refine ⟨u, hupoint, hu, htrace, hprefix, ?_⟩
  rw [← originalCuffPrefixPiece_one_length u, ← originalCuffPrefixPiece_one_length q]
  exact hprefix 1

/-- Full original BV length is independent of the orientation chosen for
the specified simple target cuff. Only its whole actual trace is required. -/
theorem originalCuff_length_of_trace_covering_realSL
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y))
    (L : HalfPlaneLine) (haxis : range q.curve = M.halfPlaneCover '' L.carrier)
    (A : SL(2, ℝ)) (F : C(range q.curve, Y)) (hF : Function.Injective F)
    (hcover : ∀ z (hz : z ∈ L.carrier), N.halfPlaneCover (A • z) =
      F ⟨M.halfPlaneCover z, haxis.symm ▸ ⟨z, hz, rfl⟩⟩)
    (htrace : range F = range r.curve) : r.length = q.length := by
  obtain ⟨u, _hpoint, hu, hutrace, _hprefix, hlen⟩ :=
    q.exists_simple_image_of_trace_covering_realSL hq L haxis A F hF hcover
  exact (u.length_eq_of_simple_trace_eq r hu hr (hutrace.trans htrace)).symm.trans hlen

end LowDimensionalTopology.Geometry.Surfaces
