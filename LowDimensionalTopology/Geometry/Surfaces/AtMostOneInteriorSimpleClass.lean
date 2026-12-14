/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.EssentialSimpleFreeClasses

/-! A counting condition on actual unoriented classes in an open core.
The homotopies are taken in the ambient surface containing the core. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces


/-- Among every two simple essential circles in the region, one can be
pushed into the frontier or their unoriented free classes agree. -/
def AtMostOneInteriorSimpleClass {N : Type*} [TopologicalSpace N] (U : Set N) : Prop :=
  ∀ c d : EssentialSimpleCircle N, range c.val ⊆ U → range d.val ⊆ U →
    (∃ b : C(Circle, N), c.val.Homotopic b ∧ range b ⊆ frontier U) ∨
    (∃ b : C(Circle, N), d.val.Homotopic b ∧ range b ⊆ frontier U) ∨
    c.freeClass = d.freeClass

end LowDimensionalTopology.Geometry.Surfaces
