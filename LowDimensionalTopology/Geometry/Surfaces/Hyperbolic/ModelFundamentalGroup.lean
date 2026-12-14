module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.QuotientMetric
public import LowDimensionalTopology.Geometry.Surfaces.Topology.TorusFundamentalGroup
public import Mathlib.Algebra.Group.Equiv.Opposite
public import Mathlib.GroupTheory.Finiteness

/-! The actual quotient covering identifies the original based fundamental group with the exact
model group; the opposite-group convention is removed by inversion. Finite generation is
consequently equivalent on these same groups. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- Actual original covering monodromy identifies the fundamental group
with the exact given model group. The opposite-group convention is removed
by explicit inversion. -/
def HyperbolicSurfaceModel.fundamentalGroupModelEquiv
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (x : X) : FundamentalGroup X x ≃* M.group := by
  let D := unitDiscMobiusInvariantDomain M.group M.invariant
  let : SimplyConnectedSpace D.carrier := discRiemannSurface_simplyConnected
  let hp := mobiusDomain_noElliptic_covering D M.discontinuous M.no_elliptic
  let z := (mobiusDomainProjection_surjective D (M.homeomorph x)).choose
  have hz := (mobiusDomainProjection_surjective D (M.homeomorph x)).choose_spec
  exact ((fundamentalGroupHomeomorphMulEquiv M.homeomorph x).trans
    (hp.fundamentalGroupEquiv (x := M.homeomorph x) ⟨z, hz⟩)).trans
      (MulEquiv.inv' M.group).symm

/-- Finite generation refers to the actual group of the same given model. -/
theorem HyperbolicSurfaceModel.fundamentalGroup_fg_iff
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (x : X) :
    Group.FG (FundamentalGroup X x) ↔ M.group.FG := by
  let E := M.fundamentalGroupModelEquiv x
  constructor
  · intro h
    let := h
    let := Group.fg_of_surjective (f := E.toMonoidHom) E.surjective
    exact (Group.fg_iff_subgroup_fg M.group).mp inferInstance
  · intro h
    let := (Group.fg_iff_subgroup_fg M.group).mpr h
    exact Group.fg_of_surjective (f := E.symm.toMonoidHom) E.symm.surjective

end LowDimensionalTopology.Geometry.Surfaces
