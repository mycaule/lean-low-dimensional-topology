/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCuffFixedWord
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMirrorMarkedTransport
public import LowDimensionalTopology.Geometry.Teichmuller.CircleNullHomotopyDescent
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.CircleHomeomorphHomotopy

/-!
# Whole original cuff periods under an actual covering homeomorphism

A homeomorphism between the actual surfaces carries an embedded full cuff
clock to one of the two full orientations of the target cuff.  The same
intertwined deck matrix therefore covers the target original cuff or its
reverse.  These statements use no smoothness of the homeomorphism.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Hyperbolic LiZhongQC

/-- The full original simple clock descends to an actual embedded circle,
also on a noncompact original surface. -/
theorem original_simple_clock_exists_circle
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    ∃ c : C(Circle, X), Function.Injective c ∧ range c = range q.curve ∧
      FreelyHomotopic (circleRepresentativeLoop c) q.toLoop := by
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have hcont : Continuous (q.periodic.lift : AddCircle (1 : ℝ) → X) :=
    continuous_coinduced_dom.2 q.continuous
  let c : C(Circle, X) :=
    ⟨fun z => q.periodic.lift (e.symm z), hcont.comp e.symm.continuous⟩
  have hexp (t : I) : e ((t : ℝ) : AddCircle (1 : ℝ)) = Circle.expLoop t := by
    dsimp only [e]
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, Circle.expLoop_apply]
    simp only [div_one]
  refine ⟨c, hq.comp e.symm.injective, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      have hm (w : AddCircle (1 : ℝ)) : q.periodic.lift w ∈ range q.curve := by
        induction w using QuotientAddGroup.induction_on with
        | H t => exact ⟨t, rfl⟩
      exact hm (e.symm z)
    · rintro ⟨t, rfl⟩
      refine ⟨e (t : AddCircle (1 : ℝ)), ?_⟩
      change q.periodic.lift (e.symm (e (t : AddCircle (1 : ℝ)))) = q.curve t
      simpa only [e.symm_apply_apply] using q.periodic.lift_coe t
  · apply s30b_fh_of_eq
    intro t
    change q.periodic.lift (e.symm (Circle.expLoop t)) = q.curve (t : ℝ)
    simpa only [← hexp t, e.symm_apply_apply] using q.periodic.lift_coe (t : ℝ)

/-- A genuine homeomorphism carrying one original embedded cuff image onto
another preserves its entire free class, with one of the two orientations.
No differentiability or regularity of the transported clock is assumed. -/
theorem original_mapped_simple_cuff_free_or_reverse
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y))
    (E : X ≃ₜ Y) (htrace : E '' range q.curve = range r.curve) :
    FreelyHomotopic ⟨E q.toLoop.1, q.toLoop.2.map E.continuous⟩ r.toLoop ∨
      FreelyHomotopic ⟨E q.toLoop.1, q.toLoop.2.map E.continuous⟩
        ⟨r.toLoop.1, r.toLoop.2.symm⟩ := by
  let := S.t2Space
  obtain ⟨c, hc, hctrace, hcfree⟩ := original_simple_clock_exists_circle q hq
  obtain ⟨d, hd, hdtrace, hdfree⟩ := original_simple_clock_exists_circle r hr
  let a : C(Circle, Y) := (ContinuousMap.ofClass E).comp c
  have ha : Function.Injective a := E.injective.comp hc
  have had : range a = range d := by
    change range (E ∘ c) = range d
    rw [range_comp, hctrace, htrace, hdtrace]
  let ea : Circle ≃ₜ range a := (a.continuous.isClosedEmbedding ha).isEmbedding.toHomeomorph
  let ed : Circle ≃ₜ range d := (d.continuous.isClosedEmbedding hd).isEmbedding.toHomeomorph
  let e : Circle ≃ₜ Circle := ea.trans ((Homeomorph.setCongr had).trans ed.symm)
  have hcomp : d.comp (ContinuousMap.ofClass e) = a := by
    ext z
    exact congrArg Subtype.val (ed.apply_symm_apply ((Homeomorph.setCongr had) (ea z)))
  have hmap : FreelyHomotopic (circleRepresentativeLoop a)
      ⟨E q.toLoop.1, q.toLoop.2.map E.continuous⟩ :=
    s30b_fh_map E.continuous hcfree
  rcases Auxiliary.Topology.circleHomeomorph_homotopic_id_or_reversal e with he | he
  · left
    have hh : a.Homotopic d := by
      simpa only [hcomp, ContinuousMap.comp_id] using
        (ContinuousMap.Homotopic.refl d).comp he
    exact s30b_fh_trans (s30b_fh_symm hmap)
      (s30b_fh_trans (circleRepresentativeLoop_homotopic hh) hdfree)
  · right
    have hh : a.Homotopic (d.comp circleReversal) := by
      simpa only [hcomp] using (ContinuousMap.Homotopic.refl d).comp he
    exact s30b_fh_trans (s30b_fh_symm hmap)
      (s30b_fh_trans (circleRepresentativeLoop_homotopic hh)
        (s30b_fh_trans (circleRepresentativeLoop_reverse d)
          (originalFreeHomotopy_reverse hdfree)))

/-- A literal covering square and a literal deck intertwining transport
the SAME full covering period, without selecting a conjugate or a root. -/
theorem covers_map_of_actual_intertwiner
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : ℍ → X} {q : ℍ → Y} (E : C(X, Y)) (F : C(ℍ, ℍ))
    (hsquare : ∀ u, q (F u) = E (p u))
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hintertwine : ∀ u, F (A • u) = B • F u)
    (α : Loop X) (hcov : Covers p A α) :
    Covers q B ⟨E α.1, α.2.map E.continuous⟩ := by
  obtain ⟨γ, hγ, hproj, hend⟩ := hcov
  refine ⟨fun t => F (γ t), F.continuous.comp_continuousOn hγ, ?_, ?_⟩
  · intro t ht
    rw [hsquare, hproj t ht, Path.extend_apply _ ht, Path.extend_apply _ ht]
    rfl
  · change F (γ 1) = B • F (γ 0)
    rw [hend, hintertwine]

/-- When the square carries a simple source cuff onto a simple target
cuff, its fixed intertwined matrix covers the full target original clock,
in one of its two genuine orientations. -/
theorem original_cuff_covers_or_reverse_of_actual_intertwiner
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y))
    (E : X ≃ₜ Y) (F : C(ℍ, ℍ))
    (hsquare : ∀ u, N.halfPlaneCover (F u) = E (M.halfPlaneCover u))
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hintertwine : ∀ u, F (A • u) = B • F u)
    (hcov : Covers M.halfPlaneCover A q.toLoop)
    (hdeck : ∀ u, N.halfPlaneCover (B • u) = N.halfPlaneCover u)
    (htrace : E '' range q.curve = range r.curve) :
    Covers N.halfPlaneCover B r.toLoop ∨
      Covers N.halfPlaneCover B ⟨r.toLoop.1, r.toLoop.2.symm⟩ := by
  let := S.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := N.exists_halfPlaneCover_uniformization
  have hBΓ : B ∈ Γ := (hΓ B).mpr hdeck
  have hc := covers_map_of_actual_intertwiner (ContinuousMap.ofClass E) F hsquare A B
    hintertwine q.toLoop hcov
  rcases original_mapped_simple_cuff_free_or_reverse q r hq hr E htrace with h | h
  · exact Or.inl (covers_of_oriented_free_homotopy hp B hBΓ hc h)
  · exact Or.inr (covers_of_oriented_free_homotopy hp B hBΓ hc h)

end LowDimensionalTopology.Geometry.Teichmuller
