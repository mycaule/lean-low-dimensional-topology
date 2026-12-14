module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalHarmonicEichlerSpatialJets
public import LowDimensionalTopology.Statements.Teichmuller.CanonicalHarmonicEichlerJets

/-! # The canonical harmonic Eichler jets on each original closed surface -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation

universe u

/-- The actual normalized symmetric family has the normalized holomorphic
primitive and all three full real Fréchet jets in the original contract. -/
theorem canonicalHarmonicEichlerJets :
    LowDimensionalTopology.Unproved.Teichmuller.CanonicalHarmonicEichlerJets.{u} := by
  intro X inst R Γ p hp q
  refine ⟨canonicalEichlerPrimitive R p q,
    canonicalEichlerPrimitive_holomorphic R p hp q,
    fun z hz => canonicalEichlerPrimitive_third_derivative R p hp q hz,
    (canonicalEichlerPrimitive_continuous R p hp q).continuousOn,
    canonicalEichlerPrimitive_zero R p hp q,
    canonicalEichlerPrimitive_one R p hp q,
    canonicalEichlerPrimitive_infty R p hp q,
    canonicalFamily_spatial_contDiff_one R p hp q, ?_⟩
  intro z
  exact ⟨canonicalFamily_eichlerPointJet R p hp q z,
    canonicalFamily_eichlerDzJet R p hp q z,
    canonicalFamily_eichlerDzbarJet R p hp q z⟩

end LowDimensionalTopology.Geometry.Teichmuller.HarmonicFirstVariation
