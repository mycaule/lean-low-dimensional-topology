module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AngularCorrectionPowers

/-! The inverse of the same actual global angular correction retains the
opposite entire collar formula, including at the canonical strip boundary. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Hyperbolic Fuchsian
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)

theorem angular_correction_inverse_collar
    {X : Type} [TopologicalSpace X] (p : ℍ → X)
    (θ : Width) (s t : ℝ) (C : X ≃ₜ X)
    (hC : ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      C (p z) = p (elementaryMap θ (-t) z)) :
    ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      C.symm (p z) = p (elementaryMap θ t z) := by
  intro z hz
  apply C.injective
  rw [Homeomorph.apply_symm_apply,
    hC _ ((elementaryMap_mem_canonical_strip_iff θ t s z).mpr hz), elementaryMap_add]
  simp only [neg_add_cancel, elementaryMap_zero]

theorem angular_correction_inverse_off
    {X : Type} [TopologicalSpace X] (C : X ≃ₜ X) (Z : Set X)
    (hoff : ∀ x, x ∉ Z → C x = x) : ∀ x, x ∉ Z → C.symm x = x := by
  intro x hx
  apply C.injective
  rw [Homeomorph.apply_symm_apply, hoff x hx]

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
