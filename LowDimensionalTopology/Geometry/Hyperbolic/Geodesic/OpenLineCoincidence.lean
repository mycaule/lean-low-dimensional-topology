module
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.Transversals
/-! Equality of genuine complete h-lines from a nonempty open piece.
The proof is reused unchanged from the original reflection-axis construction:
a true unit-speed parameter supplies two genuinely different points. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Hyperbolic

theorem halfPlaneLine_eq_of_open_segment
    (L K : HalfPlaneLine) (O : Set ℍ) (hO : IsOpen O)
    (hne : (K.carrier ∩ O).Nonempty)
    (hsub : K.carrier ∩ O ⊆ L.carrier) : K = L := by
  obtain ⟨v, hvK, hvO⟩ := hne
  obtain ⟨γ, hγiso, hγrange⟩ := K.exists_isometric_param
  obtain ⟨t₀, ht₀⟩ := hγrange.symm ▸ hvK
  have htO : γ t₀ ∈ O := ht₀.symm ▸ hvO
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ((hO.preimage hγiso.continuous).mem_nhds htO)
  let t₁ := t₀ + ε / 2
  have ht₁ : t₁ ∈ Metric.ball t₀ ε := by
    change dist (t₀ + ε / 2) t₀ < ε
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith
  have h₀ : γ t₀ ∈ K.carrier := hγrange ▸ mem_range_self t₀
  have h₁ : γ t₁ ∈ K.carrier := hγrange ▸ mem_range_self t₁
  have hne' : γ t₀ ≠ γ t₁ := by
    intro h
    have he := hγiso.injective h
    dsimp only [t₁] at he
    linarith
  exact K.eq_of_two_points L hne' h₀ h₁ (hsub ⟨h₀, htO⟩) (hsub ⟨h₁, hball ht₁⟩)

end LowDimensionalTopology.Geometry.Hyperbolic
