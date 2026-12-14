module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteFixedRingNoetherian
public import Mathlib.Basic.Complex.Basic

/-! The original complex-algebra specialization needs no extra order-invertibility premise. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller

/-- The order of a finite group is automatically a unit in every complex algebra. -/
theorem finiteFixedRing_isUnit_natCard_complex (G S : Type*) [Group G] [Finite G]
    [CommRing S] [Algebra ℂ S] : IsUnit (Nat.card G : S) := by
  have hn : (Nat.card G : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := G)).ne'
  simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hn).map (algebraMap ℂ S)

/-- Every finite group acting by ring automorphisms on a Noetherian normal
complex domain has a Noetherian normal fixed ring of the same Krull dimension.
The group is not required to preserve the supplied complex-algebra structure. -/
theorem finiteFixedRing_complex_noetherian_normal_dimension
    (G S : Type*) [Group G] [Finite G] [CommRing S] [IsDomain S] [Algebra ℂ S]
    [MulSemiringAction G S] [IsNoetherianRing S] [IsIntegrallyClosed S] :
    IsNoetherianRing (FixedPoints.subring S G) ∧
      IsIntegrallyClosed (FixedPoints.subring S G) ∧
        ringKrullDim (FixedPoints.subring S G) = ringKrullDim S :=
  finiteFixedRing_noetherian_normal_dimension G S (finiteFixedRing_isUnit_natCard_complex G S)

end LowDimensionalTopology.Geometry.Teichmuller
