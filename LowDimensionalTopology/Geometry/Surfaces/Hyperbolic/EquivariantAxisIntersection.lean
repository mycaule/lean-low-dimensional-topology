module

public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.ConnectedInvariantAxisCrossing

/-! A full equivariant homeomorphism retains every genuine crossing axis. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- An arbitrary homeomorphic deformation commuting with a hyperbolic deck
still meets every line crossing that deck's actual axis. -/
theorem axis_inter_equivariant_homeomorph_axis
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hA : realSLMobius A ≠ 1)
    (htA : 4 < (Matrix.trace A.val) ^ 2) (L : HalfPlaneLine)
    (hne : L ≠ hHyperbolicAxis A hA htA)
    (hcross : (L.carrier ∩ (hHyperbolicAxis A hA htA).carrier).Nonempty)
    (H : ℍ ≃ₜ ℍ) (hH : ∀ z : ℍ, H (A • z) = A • H z) :
    (L.carrier ∩ H '' (hHyperbolicAxis A hA htA).carrier).Nonempty := by
  let N := hHyperbolicAxis A hA htA
  have hN : IsConnected N.carrier := by
    obtain ⟨f, hf, hfrange⟩ := N.exists_isometric_param
    rw [← hfrange]
    exact isConnected_range hf.continuous
  have hNinv (z : ℍ) : A • z ∈ N.carrier ↔ z ∈ N.carrier := by
    have hi : (A • · : ℍ → ℍ) '' N.carrier = N.carrier := hHyperbolicAxis_invariant A hA htA
    constructor
    · intro hz
      obtain ⟨w, hw, he⟩ := hi.symm ▸ hz
      exact MulAction.injective A he ▸ hw
    · intro hz
      exact hi ▸ mem_image_of_mem (A • · : ℍ → ℍ) hz
  have hKinv (z : ℍ) : A • z ∈ H '' N.carrier ↔ z ∈ H '' N.carrier := by
    constructor
    · rintro ⟨w, hw, he⟩
      refine ⟨A⁻¹ • w, ?_, ?_⟩
      · exact (hNinv _).mp (by simpa only [smul_inv_smul] using hw)
      · apply MulAction.injective A
        change A • H (A⁻¹ • w) = A • z
        rw [← hH, smul_inv_smul, he]
    · rintro ⟨w, hw, rfl⟩
      exact ⟨A • w, (hNinv w).mpr hw, hH w⟩
  obtain ⟨z, hzK, hzL⟩ := connected_invariant_inter_of_hyperbolic_axis_crossing
    A hA htA L hne hcross (H '' N.carrier)
    (hN.image H H.continuous.continuousOn) hKinv
  exact ⟨z, hzL, hzK⟩

end LowDimensionalTopology.Geometry.Surfaces
