/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCuffMap
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffOrientedFreeClass
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.CircleHomeomorphHomotopy
import all LowDimensionalTopology.Geometry.Auxiliary.Topology.CircleHomeomorphHomotopy

/-! # The actual parameter direction of a marked cuff transport

The same actual homeomorphism restricts to the prescribed original cuffs.
Its real full-period clock has degree one, because the marked oriented
free class excludes the reversed traversal. No differentiability or
pointwise equality of the original cuff clocks is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic LiZhongQC

/-- The literal full original clock in an actual embedded unit circle,
with its pointwise real-time parameter retained. -/
theorem original_simple_cuff_exists_circle_parameter
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    ∃ c : C(Circle, X), Function.Injective c ∧ range c = range q.curve ∧
      ∀ t : ℝ, c (Circle.exp (2 * Real.pi * t)) = q.curve t := by
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have hcont : Continuous (q.periodic.lift : AddCircle (1 : ℝ) → X) :=
    continuous_coinduced_dom.2 q.continuous
  let c : C(Circle, X) :=
    ⟨fun z => q.periodic.lift (e.symm z), hcont.comp e.symm.continuous⟩
  refine ⟨c, hq.comp e.symm.injective, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      have hm (u : AddCircle (1 : ℝ)) : q.periodic.lift u ∈ range q.curve := by
        induction u using QuotientAddGroup.induction_on with
        | H t => exact ⟨t, rfl⟩
      exact hm (e.symm z)
    · rintro ⟨t, rfl⟩
      exact ⟨e (t : AddCircle (1 : ℝ)), congrArg q.periodic.lift (e.symm_apply_apply _)⟩
  · intro t
    have hexp : e (t : AddCircle (1 : ℝ)) = Circle.exp (2 * Real.pi * t) := by
      dsimp only [e]
      rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
      simp only [div_one]
    change q.periodic.lift (e.symm (Circle.exp (2 * Real.pi * t))) = q.curve t
    rw [← hexp, e.symm_apply_apply]
    rfl

/-- An actual homeomorphism carrying one full embedded cuff trace onto
another has a continuous actual clock with exactly degree one or minus one. -/
theorem original_mapped_simple_cuff_clock_cases
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y))
    (E : X ≃ₜ Y) (htrace : E '' range q.curve = range r.curve) :
    ∃ τ : ℝ → ℝ, Continuous τ ∧ (∀ t, E (q.curve t) = r.curve (τ t)) ∧
      ((StrictMono τ ∧ ∀ t, τ (t + 1) = τ t + 1) ∨
       (StrictAnti τ ∧ ∀ t, τ (t + 1) = τ t - 1)) := by
  let := S.t2Space
  obtain ⟨c, hc, hct, hcp⟩ := original_simple_cuff_exists_circle_parameter q hq
  obtain ⟨d, hd, hdt, hdp⟩ := original_simple_cuff_exists_circle_parameter r hr
  let a : C(Circle, Y) := (ContinuousMap.ofClass E).comp c
  have ha : Function.Injective a := E.injective.comp hc
  have had : range a = range d := by
    change range (E ∘ c) = range d
    rw [range_comp, hct, htrace, hdt]
  let ea : Circle ≃ₜ range a := (a.continuous.isClosedEmbedding ha).isEmbedding.toHomeomorph
  let ed : Circle ≃ₜ range d := (d.continuous.isClosedEmbedding hd).isEmbedding.toHomeomorph
  let e : Circle ≃ₜ Circle := ea.trans ((Homeomorph.setCongr had).trans ed.symm)
  have he (z : Circle) : d (e z) = E (c z) :=
    congrArg Subtype.val (ed.apply_symm_apply ((Homeomorph.setCongr had) (ea z)))
  obtain ⟨F, n, hn, hF, hp⟩ := Auxiliary.Topology.circleHomeomorph_unitDegree_lift e
  have hn0 : n ≠ 0 := by rcases hn with h | h <;> omega
  have hFi : Function.Injective (F : ℝ → ℝ) :=
    CircleLift.injective_lift e.injective hF hn0 hp
  have hFm := CircleLift.strictMono_or_strictAnti F.continuous hFi
  have hpos : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  let τ : ℝ → ℝ := fun t => F (2 * Real.pi * t) / (2 * Real.pi)
  have hτc : Continuous τ := (F.continuous.comp (continuous_const.mul continuous_id)).div_const _
  have hpoint (t : ℝ) : E (q.curve t) = r.curve (τ t) := by
    rw [← hcp t, ← hdp (τ t)]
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

/-- A map carrying the prescribed oriented full free class has a genuine
increasing degree-one clock on the actual cuffs. -/
theorem original_mapped_simple_cuff_positive_clock
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y))
    (E : X ≃ₜ Y) (htrace : E '' range q.curve = range r.curve)
    (hfree : FreelyHomotopic ⟨E q.toLoop.1, q.toLoop.2.map E.continuous⟩ r.toLoop) :
    ∃ τ : ℝ → ℝ, Continuous τ ∧ StrictMono τ ∧
      (∀ t, τ (t + 1) = τ t + 1) ∧ ∀ t, E (q.curve t) = r.curve (τ t) := by
  obtain ⟨τ, hτ, hpoint, hcases⟩ := original_mapped_simple_cuff_clock_cases q r hq hr E htrace
  rcases hcases with ⟨hm, hp⟩ | ⟨_hm, hp⟩
  · exact ⟨τ, hτ, hm, hp, hpoint⟩
  · exact False.elim (r.not_freelyHomotopic_reverse
      (s30b_fh_trans (s30b_fh_symm hfree)
        (r.loop_freelyHomotopic_of_negative_reparam _ τ hτ hp (fun t => hpoint t))))

/-- The actual marked transport preserves the real parameter direction
of every prescribed original full cuff. Singular continuous clocks are
allowed, and the given circle records are not replaced. -/
theorem OriginalFNMarkedTransport.exists_positive_cuff_clock
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    {D₀ : OriginalFNRealization M inc} {m : MarkedRiemannSurface.{0, 0} R}
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface} {D : OriginalFNRealization N inc}
    (t : OriginalFNMarkedTransport D₀ m D) (j : Fin (3 * g - 3)) :
    ∃ τ : ℝ → ℝ, Continuous τ ∧ StrictMono τ ∧
      (∀ s, τ (s + 1) = τ s + 1) ∧ ∀ s, t.map ((D₀.cuff j).curve s) = (D.cuff j).curve (τ s) := by
  exact original_mapped_simple_cuff_positive_clock (D₀.cuff j) (D.cuff j)
    (D₀.simple j) (D.simple j) t.map (t.map_image_cuff j)
    (s30b_fh_trans (s30b_fh_of_homotopic t.marking_homotopy (D₀.cuff j).toLoop)
      (t.cuff_orientation j))

end LowDimensionalTopology.Geometry.Teichmuller
