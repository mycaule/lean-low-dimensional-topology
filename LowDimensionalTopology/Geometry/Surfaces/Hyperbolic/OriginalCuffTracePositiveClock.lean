/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCuffOrientation
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.CircleHomeomorphHomotopy
import all LowDimensionalTopology.Geometry.Auxiliary.Topology.CircleHomeomorphHomotopy
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PeriodicLocalGeodesicTrace

/-! Positive full-period clocks for an actual cuff trace embedding. No
ambient surface map or extension of the cuff map is needed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic LiZhongQC

/-- The same full original parameter, valued in its actual trace. -/
def originalCuffTraceParameter {X : Type} [TopologicalSpace X]
    {R : RiemannSurface X} {M : HyperbolicSurfaceModel R}
    (q : OriginalClosedGeodesic M) : C(ℝ, range q.curve) :=
  ⟨fun t => ⟨q.curve t, mem_range_self t⟩, q.continuous.subtype_mk _⟩

/-- The literal full curve mapped by a continuous map of its trace. -/
def originalCuffTraceCurve {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {M : HyperbolicSurfaceModel R}
    (q : OriginalClosedGeodesic M) (f : C(range q.curve, Y)) : C(ℝ, Y) :=
  f.comp (originalCuffTraceParameter q)

/-- Mapping the actual trace retains the original whole period. -/
theorem originalCuffTraceCurve_periodic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {M : HyperbolicSurfaceModel R}
    (q : OriginalClosedGeodesic M) (f : C(range q.curve, Y)) :
    Function.Periodic (originalCuffTraceCurve q f) 1 := by
  intro t
  exact congrArg f (Subtype.ext (q.periodic t))

/-- The actual loop of one original full traversal under a trace map. -/
def originalCuffTraceLoop {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {M : HyperbolicSurfaceModel R}
    (q : OriginalClosedGeodesic M) (f : C(range q.curve, Y)) : Loop Y :=
  periodicCurveLoop (originalCuffTraceCurve q f) (originalCuffTraceCurve_periodic q f)

/-- A continuous actual embedding of one whole cuff trace onto another
has degree one or minus one in their unchanged original clocks. -/
theorem original_trace_simple_cuff_clock_cases
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y))
    (f : C(range q.curve, Y)) (hf : Function.Injective f)
    (htrace : range f = range r.curve) :
    ∃ τ : ℝ → ℝ, Continuous τ ∧ (∀ t, originalCuffTraceCurve q f t = r.curve (τ t)) ∧
      ((StrictMono τ ∧ ∀ t, τ (t + 1) = τ t + 1) ∨
       (StrictAnti τ ∧ ∀ t, τ (t + 1) = τ t - 1)) := by
  let := S.t2Space
  obtain ⟨c, hc, hct, hcp⟩ := Teichmuller.original_simple_cuff_exists_circle_parameter q hq
  obtain ⟨d, hd, hdt, hdp⟩ := Teichmuller.original_simple_cuff_exists_circle_parameter r hr
  let cc : C(Circle, range q.curve) :=
    ⟨fun z => ⟨c z, hct ▸ mem_range_self z⟩, c.continuous.subtype_mk _⟩
  have hcc : Function.Surjective cc := by
    intro x
    have hx : x.val ∈ range c := by rw [hct]; exact x.property
    obtain ⟨z, hz⟩ := hx
    exact ⟨z, Subtype.ext hz⟩
  have hccpoint (t : ℝ) : cc (Circle.exp (2 * Real.pi * t)) =
      ⟨q.curve t, mem_range_self t⟩ := Subtype.ext (hcp t)
  let a : C(Circle, Y) := f.comp cc
  have ha : Function.Injective a := by
    intro z w h
    exact hc (congrArg Subtype.val (hf h))
  have had : range a = range d := by
    change range (f ∘ cc) = range d
    rw [range_comp, hcc.range_eq, image_univ, htrace, hdt]
  let ea : Circle ≃ₜ range a := (a.continuous.isClosedEmbedding ha).isEmbedding.toHomeomorph
  let ed : Circle ≃ₜ range d := (d.continuous.isClosedEmbedding hd).isEmbedding.toHomeomorph
  let e : Circle ≃ₜ Circle := ea.trans ((Homeomorph.setCongr had).trans ed.symm)
  have he (z : Circle) : d (e z) = f (cc z) :=
    congrArg Subtype.val (ed.apply_symm_apply ((Homeomorph.setCongr had) (ea z)))
  obtain ⟨F, n, hn, hF, hp⟩ := Auxiliary.Topology.circleHomeomorph_unitDegree_lift e
  have hn0 : n ≠ 0 := by rcases hn with h | h <;> omega
  have hFi : Function.Injective (F : ℝ → ℝ) :=
    CircleLift.injective_lift e.injective hF hn0 hp
  have hFm := CircleLift.strictMono_or_strictAnti F.continuous hFi
  have hpos : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  let τ : ℝ → ℝ := fun t => F (2 * Real.pi * t) / (2 * Real.pi)
  have hτc : Continuous τ := (F.continuous.comp (continuous_const.mul continuous_id)).div_const _
  have hpoint (t : ℝ) : originalCuffTraceCurve q f t = r.curve (τ t) := by
    change f ⟨q.curve t, mem_range_self t⟩ = _
    rw [← hccpoint t, ← hdp (τ t)]
    have heq : 2 * Real.pi * τ t = F (2 * Real.pi * t) := by
      dsimp only [τ]
      exact mul_div_cancel₀ _ hpos.ne'
    rw [heq, hF]
    exact (he _).symm
  refine ⟨τ, hτc, hpoint, ?_⟩
  rcases hn with hn | hn
  · have hmono : StrictMono (F : ℝ → ℝ) := by
      rcases hFm with hm | hm
      · exact hm
      · have hl := hm hpos
        have hper := hp 0
        rw [zero_add, hn, Int.cast_one, one_mul] at hper
        linarith
    left
    refine ⟨fun x y hxy => (div_lt_div_iff_of_pos_right hpos).mpr
      (hmono (mul_lt_mul_of_pos_left hxy hpos)), ?_⟩
    intro t
    dsimp only [τ]
    rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring, hp,
      hn, Int.cast_one, one_mul, add_div, div_self hpos.ne']
  · have hanti : StrictAnti (F : ℝ → ℝ) := by
      rcases hFm with hm | hm
      · have hl := hm hpos
        have hper := hp 0
        rw [zero_add, hn, Int.cast_neg, Int.cast_one, neg_one_mul] at hper
        linarith
      · exact hm
    right
    refine ⟨fun x y hxy => (div_lt_div_iff_of_pos_right hpos).mpr
      (hanti (mul_lt_mul_of_pos_left hxy hpos)), ?_⟩
    intro t
    dsimp only [τ]
    rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring, hp,
      hn, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg, sub_div, div_self hpos.ne']

/-- The actual oriented full free class forces positive degree and gives
an increasing full-period clock for the trace map itself. -/
theorem original_trace_simple_cuff_positive_clock
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y))
    (f : C(range q.curve, Y)) (hf : Function.Injective f)
    (htrace : range f = range r.curve)
    (hfree : FreelyHomotopic (originalCuffTraceLoop q f) r.toLoop) :
    ∃ τ : ℝ → ℝ, Continuous τ ∧ StrictMono τ ∧
      (∀ t, τ (t + 1) = τ t + 1) ∧ ∀ t, originalCuffTraceCurve q f t = r.curve (τ t) := by
  obtain ⟨τ, hτ, hpoint, hcases⟩ := original_trace_simple_cuff_clock_cases q r hq hr f hf htrace
  rcases hcases with ⟨hm, hp⟩ | ⟨_hm, hp⟩
  · exact ⟨τ, hτ, hm, hp, hpoint⟩
  · exact False.elim (r.not_freelyHomotopic_reverse
      (s30b_fh_trans (s30b_fh_symm hfree)
        (r.loop_freelyHomotopic_of_negative_reparam _ τ hτ hp (fun t => hpoint t))))

end LowDimensionalTopology.Geometry.Surfaces
