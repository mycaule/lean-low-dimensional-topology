/-
Selected fundamental-domain predicate from
xiaodaonaoyangyang-prog/takhtajan_teo_wp, commit
8f343944cb72613d5e5b76e23e6717ee06079637,
TakhtajanTeo/Ch1/S8_FiniteDimensional.lean. Apache-2.0.
The mathematical namespace and definition are retained; imports are reduced.
-/
module

public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.DiscFuchsian

@[expose] public section
set_option autoImplicit false

open Set MeasureTheory

namespace TakhtajanTeo

/-- A measurable fundamental domain, identifying matrices with the same action. -/
def IsFundDomainOn (Γ : Subgroup SL2C) (D F : Set ℂ) : Prop :=
  MeasurableSet F ∧ F ⊆ D ∧
    (∀ᵐ z ∂(volume.restrict D), ∃ g ∈ Γ, mob g z ∈ F) ∧
      ∀ g ∈ Γ, ∀ h ∈ Γ, mob g ≠ mob h →
        volume (mob g ⁻¹' F ∩ mob h ⁻¹' F ∩ D) = 0

end TakhtajanTeo
