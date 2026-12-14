/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularSameMapRealization

/-! The actual raw marking's full oriented free classes suffice for the
same-map realization. Its genuine marking homotopy transfers them to the
smooth representative used by the original marked-surface record. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic

set_option backward.isDefEq.respectTransparency false in
/-- Keep every object of the same-map construction while accepting the
literal raw marking's full loop classes. The existing marking homotopy
performs the actual free-class transfer internally. -/
theorem OriginalFNRealization.exists_same_raw_map_marked_realization
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (n : MarkedRiemannSurface.{0, 0} R)
    (N : HyperbolicSurfaceModel n.surface.toRiemannSurface)
    (m : X ≃ₜ n.carrier)
    (q : Fin (3 * g - 3) → OriginalClosedGeodesic N)
    (hsimple : ∀ j, Function.Injective ((q j).periodic.lift : AddCircle (1 : ℝ) → n.carrier))
    (himage : ∀ j, m '' range (D.cuff j).curve = range (q j).curve)
    (hmark : ContinuousMap.Homotopic (ContinuousMap.ofClass m) n.markingMap)
    (hfree : ∀ j, LiZhongQC.FreelyHomotopic
      ⟨m (D.cuff j).toLoop.1, (D.cuff j).toLoop.2.map m.continuous⟩
      (q j).toLoop) :
    ∃ (E : OriginalFNRealization N inc) (u : OriginalFNMarkedTransport D n E)
      (F0 : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension),
      E.cuff = q ∧ u.map = m ∧
      (∀ a, (E.component a).val = m '' (D.component a).val) ∧
      (∀ a, F0 a '' (D.pants a).kernel = (E.pants a).kernel) ∧
      (∀ a, F0 a '' closure (D.pants a).kernel = closure (E.pants a).kernel) ∧
      (∀ a x, (E.pants a).projection (F0 a x) = m ((D.pants a).projection x)) ∧
      (∀ a i, F0 a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve) ∧
      ∀ a x, (u.closureMap a x).val = F0 a x.val := by
  apply OriginalFNRealization.exists_same_map_marked_realization D n N m q hsimple himage hmark
  intro j
  exact LiZhongQC.s30b_fh_trans
    (LiZhongQC.s30b_fh_of_homotopic hmark.symm (D.cuff j).toLoop) (hfree j)

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
