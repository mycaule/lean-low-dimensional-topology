/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.DiscreteGroups.LimitSet.LimitSets

/-!
# Limit sets under actual equivariant sphere homeomorphisms

Minimality of the original limit sets suffices to transport them through a
homeomorphism intertwining the two full group actions. In particular, the map
need not be conformal: a genuine reflection normalizing the original group
also preserves its limit set. No discreteness or new boundary model is used.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set

namespace LowDimensionalTopology.Geometry.DiscreteGroups

/-- An actual equivariant homeomorphism of the compactified complex plane
transports the full original limit set, including its accumulation points. -/
theorem mobiusLimitSet_image_of_equivariant
    {H K : Subgroup Mobius.complexMobiusGroup}
    (hH : IsNonElementary H) (hK : IsNonElementary K)
    (e : Mobius.ExtendedComplex ≃ₜ Mobius.ExtendedComplex) (σ : H ≃ K)
    (he : ∀ (g : H) (z : Mobius.ExtendedComplex), e (g • z) = σ g • e z) :
    e '' mobiusLimitSet H = mobiusLimitSet K := by
  have hpre : mobiusLimitSet H ⊆ e ⁻¹' mobiusLimitSet K := by
    refine mobiusLimitSet_minimal H hH _
      ((mobiusLimitSet_isClosed K).preimage e.continuous) ?_ ?_
    · obtain ⟨z, hz⟩ := mobiusLimitSet_nonempty K hK
      exact ⟨e.symm z, by simpa only [mem_preimage, e.apply_symm_apply] using hz⟩
    · intro g z hz
      change e (g • z) ∈ mobiusLimitSet K
      rw [he]
      exact mobiusLimitSet_invariant K (σ g) hz
  have himage : mobiusLimitSet K ⊆ e '' mobiusLimitSet H := by
    refine mobiusLimitSet_minimal K hK _
      (e.isClosedMap _ (mobiusLimitSet_isClosed H))
      ((mobiusLimitSet_nonempty H hH).image e) ?_
    rintro g _ ⟨z, hz, rfl⟩
    refine ⟨σ.symm g • z, mobiusLimitSet_invariant H (σ.symm g) hz, ?_⟩
    rw [he, σ.apply_symm_apply]
  exact Subset.antisymm (image_subset_iff.mpr hpre) himage

end LowDimensionalTopology.Geometry.DiscreteGroups
