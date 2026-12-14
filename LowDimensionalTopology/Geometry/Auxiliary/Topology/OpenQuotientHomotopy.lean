/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import Mathlib.Topology.Homotopy.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped unitInterval
namespace LowDimensionalTopology.Geometry.Auxiliary.Topology

/-- A genuine fiber-preserving homotopy descends continuously through an
actual open quotient. The choice of representatives need not be continuous. -/
theorem homotopic_of_open_quotient_homotopy
    {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) (hp : Continuous p) (hopen : IsOpenMap p) (hsurj : Function.Surjective p)
    (L : C(I × E, E)) (f g : C(B, B))
    (hzero : ∀ x, p (L (0, x)) = f (p x))
    (hone : ∀ x, p (L (1, x)) = g (p x))
    (hfiber : ∀ (t : I) x y, p x = p y → p (L (t, x)) = p (L (t, y))) :
    ContinuousMap.Homotopic f g := by
  let s : B → E := fun y => (hsurj y).choose
  have hs (y : B) : p (s y) = y := (hsurj y).choose_spec
  let H : C(I × B, B) :=
    { toFun := fun z => p (L (z.1, s z.2))
      continuous_toFun := by
        let q : I × E → I × B := fun z => (z.1, p z.2)
        have hqC : Continuous q := continuous_fst.prodMk (hp.comp continuous_snd)
        have hqS : Function.Surjective q := by
          intro z
          exact ⟨(z.1, s z.2), Prod.ext rfl (hs z.2)⟩
        have hqO : IsOpenMap q := IsOpenMap.id.prodMap hopen
        apply (hqO.isQuotientMap hqC hqS).continuous_iff.mpr
        have heq : (fun z : I × E => p (L (z.1, s (p z.2)))) = p ∘ L := by
          funext z
          exact hfiber z.1 _ z.2 (hs (p z.2))
        change Continuous (fun z : I × E => p (L (z.1, s (p z.2))))
        rw [heq]
        exact hp.comp L.continuous }
  refine ⟨{ toContinuousMap := H, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro y
    change p (L (0, s y)) = f y
    rw [hzero, hs]
  · intro y
    change p (L (1, s y)) = g y
    rw [hone, hs]

end LowDimensionalTopology.Geometry.Auxiliary.Topology
