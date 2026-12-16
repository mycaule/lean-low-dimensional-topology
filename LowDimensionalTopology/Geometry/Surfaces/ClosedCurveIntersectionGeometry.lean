/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

The simple crossing partner is supplied by Google DeepMind formal-papers,
commit e40841e338ca701766205118b02a9f4339ceef94 (Apache 2.0), through the
explicit original-circle bridges imported below. Source and mathematical
references are retained under External/PaperLib.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibCurveIntersection
public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibBaerSurfaceModel
public import LowDimensionalTopology.Geometry.Surfaces.ClosedCurveIntersectionDisjointRepresentatives
public import LowDimensionalTopology.Geometry.Surfaces.EssentialSimpleClassHomeomorph

/-! # The original closed-surface intersection geometry contract

The original genus witness gives an actual homeomorphism to the standard
surface. Transporting the proved all-representative intersection statement
preserves the original essential simple free classes. The finite-intersection
and zero-diagonal clauses are the already proved original metric results.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces
open Teichmuller

/-- On the original closed surface of genus at least two, every essential
simple free class has another class meeting it for every representative pair. -/
theorem exists_unavoidable_dual_of_genus
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g) (a : EssentialSimpleFreeClass X) :
    ∃ b : EssentialSimpleFreeClass X, ∀ c d : EssentialSimpleCircle X,
      c.freeClass = a → d.freeClass = b → (range c.val ∩ range d.val).Nonempty := by
  let e := originalHomeomorphPaperLibHyperbolicSurface R hg hgenus
  let E := essentialSimpleFreeClassEquiv e
  obtain ⟨β, hβ⟩ := PaperLibAxis.unavoidable_duals hg (E a)
  refine ⟨E.symm β, ?_⟩
  intro c d hc hd
  have hc' : (c.mapHomeomorph e).freeClass = E a := congrArg E hc
  have hd' : (d.mapHomeomorph e).freeClass = β :=
    (congrArg E hd).trans (E.apply_symm_apply β)
  obtain ⟨y, ⟨u, hu⟩, ⟨v, hv⟩⟩ := hβ (c.mapHomeomorph e) (d.mapHomeomorph e) hc' hd'
  refine ⟨c.val u, mem_range_self u, ⟨v, ?_⟩⟩
  exact e.injective (hv.trans hu.symm)

/-- The entire unchanged original intersection-geometry proposition, with
no crossing-partner, tameness, or extra smoothness hypothesis. -/
theorem closedCurveIntersectionGeometry
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g) :
    (∀ a b : EssentialSimpleFreeClass X,
      ∃ c d : EssentialSimpleCircle X,
        c.freeClass = a ∧ d.freeClass = b ∧
          (Set.range c.val ∩ Set.range d.val).Finite) ∧
    (∀ a : EssentialSimpleFreeClass X,
      ∃ c d : EssentialSimpleCircle X,
        c.freeClass = a ∧ d.freeClass = a ∧
          Disjoint (Set.range c.val) (Set.range d.val)) ∧
    ∀ a : EssentialSimpleFreeClass X,
      ∃ b : EssentialSimpleFreeClass X,
        ∀ c d : EssentialSimpleCircle X,
          c.freeClass = a → d.freeClass = b →
            (Set.range c.val ∩ Set.range d.val).Nonempty :=
  (closedCurveIntersectionGeometry_iff_unavoidable_duals R hg hgenus).mpr
    (exists_unavoidable_dual_of_genus R hg hgenus)

end LowDimensionalTopology.Geometry.Surfaces
