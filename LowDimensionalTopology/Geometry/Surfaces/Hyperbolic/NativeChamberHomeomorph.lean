module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCutChamberCover

/-! Actual complementary native chambers under a full covering
homeomorphism, before choosing any pants model or boundary coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic

def NativeCutChamber.transport {K K' : Set ℍ} (C : NativeCutChamber K)
    (F : ℍ ≃ₜ ℍ) (hK : F '' K = K') : NativeCutChamber K' := by
  have hcompl : F '' Kᶜ = K'ᶜ := by
    rw [← hK]
    exact F.toEquiv.image_compl K
  refine ⟨F '' C.val, ?_⟩
  obtain ⟨u, hu, huC⟩ := C.property
  refine ⟨F u, hcompl ▸ mem_image_of_mem F hu, ?_⟩
  have h := F.image_connectedComponentIn hu
  rw [hcompl, huC] at h
  exact h.symm

@[simp] theorem NativeCutChamber.transport_val {K K' : Set ℍ} (C : NativeCutChamber K)
    (F : ℍ ≃ₜ ℍ) (hK : F '' K = K') : (C.transport F hK).val = F '' C.val := rfl

end LowDimensionalTopology.Geometry.Hyperbolic

namespace LowDimensionalTopology.Geometry.Surfaces

theorem homeomorphic_cover_square_image_preimage
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : ℍ → X) (q : ℍ → Y) (f : X ≃ₜ Y) (F : ℍ ≃ₜ ℍ)
    (hF : ∀ z, q (F z) = f (p z)) (K : Set X) :
    F '' (p ⁻¹' K) = q ⁻¹' (f '' K) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_preimage, hF]
    exact mem_image_of_mem f hw
  · intro hz
    refine ⟨F.symm z, ?_, F.apply_symm_apply z⟩
    have he : f (p (F.symm z)) ∈ f '' K := by
      rw [← hF, F.apply_symm_apply]
      exact hz
    obtain ⟨w, hw, hwe⟩ := he
    change p (F.symm z) ∈ K
    exact f.injective hwe ▸ hw

end LowDimensionalTopology.Geometry.Surfaces
