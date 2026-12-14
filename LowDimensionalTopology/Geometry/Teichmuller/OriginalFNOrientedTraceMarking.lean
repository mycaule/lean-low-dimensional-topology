/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNDescendedPantsMarking
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMappedCuffPeriods
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalReflectionCorrectedMarking

/-! A trace-preserving actual marking selects each actual target cuff in
one of its two parametrized orientations. A cuff-preserving negative
reference map then corrects the global orientation, while smoothing
retains the same original target and all oriented free cuff classes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic LiZhongQC

/-- An actual homeomorphic image of a simple original cuff chooses an
actual target cuff orientation, with the same trace and full length. -/
theorem exists_oriented_simple_geodesic_of_homeomorphic_trace
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y))
    (f : X ≃ₜ Y) (himage : f '' range q.curve = range r.curve) :
    ∃ r' : OriginalClosedGeodesic N,
      Function.Injective (r'.periodic.lift : AddCircle (1 : ℝ) → Y) ∧
      range r'.curve = range r.curve ∧ r'.length = r.length ∧
      ((∀ t, r'.curve t = r.curve t) ∨ (∀ t, r'.curve t = r.curve (-t))) ∧
      FreelyHomotopic ⟨f q.toLoop.1, q.toLoop.2.map f.continuous⟩ r'.toLoop := by
  rcases original_mapped_simple_cuff_free_or_reverse q r hq hr f himage with hf | hf
  · exact ⟨r, hr, rfl, rfl, Or.inl (fun _ => rfl), hf⟩
  · obtain ⟨r', hr', hpoint, hlen, hfree⟩ := r.exists_actual_parametric_reverse hr
    have htrace : range r'.curve = range r.curve := by
      ext y
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨-t, (hpoint t).symm⟩
      · rintro ⟨t, rfl⟩
        exact ⟨-t, by rw [hpoint, neg_neg]⟩
    exact ⟨r', hr', htrace, hlen, Or.inr hpoint, s30b_fh_trans hf (s30b_fh_symm hfree)⟩

/-- A genuine cuff-preserving negative reference map corrects the
actual descended marking's orientation. Every chosen cuff remains on the
same original target with the same full length and trace; its orientation
is explicitly allowed to be the actual parametric reverse. -/
theorem OriginalFNRealization.exists_positive_smooth_marked_trace_family
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (S : ClosedRiemannSurface Y)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (N : HyperbolicSurfaceModel S.toRiemannSurface)
    (c : Fin (3 * g - 3) → OriginalClosedGeodesic N)
    (hc : ∀ j, Function.Injective ((c j).periodic.lift : AddCircle (1 : ℝ) → Y))
    (f : X ≃ₜ Y) (himage : ∀ j, f '' range (D.cuff j).curve = range (c j).curve)
    (J : X ≃ₜ X) (hJcuff : ∀ j, J '' range (D.cuff j).curve = range (D.cuff j).curve)
    (hJ : let := R.t2Space
      let := R.toRiemannAtlas.toChartedSpace
      R.toRiemannSurface.complexHomologicalOrientation.comap J.isOpenEmbedding ≠
        R.toRiemannSurface.complexHomologicalOrientation) :
    ∃ F : SmoothSurfaceEquiv R.toRiemannSurface S.toRiemannSurface,
      PreservesComplexOrientation R.toRiemannAtlas S.toRiemannAtlas F.toHomeomorph ∧
      ∃ c' : Fin (3 * g - 3) → OriginalClosedGeodesic N,
        (∀ j, Function.Injective ((c' j).periodic.lift : AddCircle (1 : ℝ) → Y)) ∧
        (∀ j, range (c' j).curve = range (c j).curve) ∧
        (∀ j, (c' j).length = (c j).length) ∧
        (∀ j, (∀ t, (c' j).curve t = (c j).curve t) ∨
          (∀ t, (c' j).curve t = (c j).curve (-t))) ∧
        ∀ j, FreelyHomotopic
          ⟨F.toHomeomorph (D.cuff j).toLoop.1, (D.cuff j).toLoop.2.map F.toHomeomorph.continuous⟩
          (c' j).toLoop := by
  obtain ⟨F, hF, hh⟩ := exists_positive_smooth_in_original_or_reflected_homotopy_class R S hg hR f J hJ
  have hchosen : ∃ k : X ≃ₜ Y,
      ContinuousMap.Homotopic (ContinuousMap.ofClass k) (ContinuousMap.ofClass F.toHomeomorph) ∧
      ∀ j, k '' range (D.cuff j).curve = range (c j).curve := by
    rcases hh with hh | hh
    · exact ⟨f, hh, himage⟩
    · refine ⟨J.trans f, hh, fun j => ?_⟩
      change (fun x : X => f (J x)) '' range (D.cuff j).curve = _
      rw [← image_image f J (range (D.cuff j).curve), hJcuff j, himage j]
  obtain ⟨k, hk, hki⟩ := hchosen
  have hex (j : Fin (3 * g - 3)) := exists_oriented_simple_geodesic_of_homeomorphic_trace
    (D.cuff j) (c j) (D.simple j) (hc j) k (hki j)
  choose c' hsimple htrace hlen hpoint hfree using hex
  refine ⟨F, hF, c', hsimple, htrace, hlen, hpoint, fun j => ?_⟩
  have hloop := s30b_fh_of_homotopic hk (D.cuff j).toLoop
  exact s30b_fh_trans (s30b_fh_symm hloop) (hfree j)

end LowDimensionalTopology.Geometry.Teichmuller
