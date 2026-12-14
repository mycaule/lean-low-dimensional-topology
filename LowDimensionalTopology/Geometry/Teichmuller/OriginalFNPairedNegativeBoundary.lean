/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Topology.StandardClosedPantsReflection

/-! Negative boundary maps which commute with an actual paired-cuff
homeomorphism. The opposite map is a genuine conjugate, so its circle
degree is negative independently of the cuff pairing's own orientation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller

variable {J : Type} {B : J × Fin 2 → Type} [∀ s, TopologicalSpace (B s)]
    (H : ∀ j, B (j, 0) ≃ₜ B (j, 1)) (κ : ∀ s, Circle ≃ₜ B s)
    (r : J → Circle ≃ₜ Circle)

/-- The first negative cuff map and its actual paired conjugate. -/
def pairedNegativeBoundary (s : J × Fin 2) : B s ≃ₜ B s := by
  rcases s with ⟨j, c⟩
  refine Fin.cases ?_ (fun k => ?_) c
  · exact (κ (j, 0)).symm.trans ((r j).trans (κ (j, 0)))
  · have hk : k = 0 := Subsingleton.elim _ _
    subst k
    exact (H j).symm.trans
      (((κ (j, 0)).symm.trans ((r j).trans (κ (j, 0)))).trans (H j))

/-- The whole actual cuff pairing commutes pointwise. -/
theorem pairedNegativeBoundary_pair (j : J) (z : B (j, 0)) :
    pairedNegativeBoundary H κ r (j, 1) (H j z) = H j (pairedNegativeBoundary H κ r (j, 0) z) := by
  change H j ((κ (j, 0)) (r j ((κ (j, 0)).symm ((H j).symm (H j z))))) = _
  rw [(H j).symm_apply_apply]
  rfl

/-- The actual parameter change of each specified circle clock. -/
def pairedNegativeBoundaryClock (s : J × Fin 2) : Circle ≃ₜ Circle :=
  (κ s).trans ((pairedNegativeBoundary H κ r s).trans (κ s).symm)

@[simp] theorem pairedNegativeBoundaryClock_zero (j : J) :
    pairedNegativeBoundaryClock H κ r (j, 0) = r j := by
  apply Homeomorph.ext
  intro v
  change (κ (j, 0)).symm (κ (j, 0) (r j ((κ (j, 0)).symm (κ (j, 0) v)))) = _
  simp only [Homeomorph.symm_apply_apply]

/-- Both copies have degree minus one; no orientation of H is input. -/
theorem pairedNegativeBoundaryClock_orientation
    (hr : ∀ j, Homeomorph.circleOrientationHom (r j) = -1) (s : J × Fin 2) :
    Homeomorph.circleOrientationHom (pairedNegativeBoundaryClock H κ r s) = -1 := by
  rcases s with ⟨j, c⟩
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hc with rfl | rfl
  · rw [pairedNegativeBoundaryClock_zero, hr]
  · let A := (κ (j, 0)).trans ((H j).trans (κ (j, 1)).symm)
    have he : pairedNegativeBoundaryClock H κ r (j, 1) = A.symm.trans ((r j).trans A) := by
      ext v
      rfl
    rw [he]
    simp [Homeomorph.circleOrientationHom_trans, Homeomorph.circleOrientationHom_symm,
      hr, mul_comm]

@[simp] theorem pairedNegativeBoundaryClock_point (s : J × Fin 2) (v : Circle) :
    κ s (pairedNegativeBoundaryClock H κ r s v) = pairedNegativeBoundary H κ r s (κ s v) := by
  exact (κ s).apply_symm_apply _

end LowDimensionalTopology.Geometry.Teichmuller
