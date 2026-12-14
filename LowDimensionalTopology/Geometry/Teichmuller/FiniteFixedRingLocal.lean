module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteFixedRingComplex
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! The fixed subring of a local ring is local, for every group action. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller

/-- An invariant unit has an invariant inverse, so units of the fixed ring
are exactly its elements that are units in the original ring. -/
theorem fixedRing_isUnit_iff (G S : Type*) [Group G] [CommRing S]
    [MulSemiringAction G S] (x : FixedPoints.subring S G) :
    IsUnit x ↔ IsUnit (x : S) := by
  refine ⟨fun hx => hx.map (FixedPoints.subring S G).subtype, ?_⟩
  rintro ⟨u, hu⟩
  have huinv (g : G) : g • ((u⁻¹ : Sˣ) : S) = ((u⁻¹ : Sˣ) : S) := by
    apply (Units.mul_right_inj u).mp
    have hgu : g • (u : S) = (u : S) := by rw [hu]; exact x.property g
    calc
      (u : S) * (g • ((u⁻¹ : Sˣ) : S)) = g • ((u : S) * ((u⁻¹ : Sˣ) : S)) := by
        rw [smul_mul', hgu]
      _ = 1 := by rw [Units.mul_inv, smul_one]
      _ = (u : S) * ((u⁻¹ : Sˣ) : S) := (Units.mul_inv u).symm
  apply IsUnit.of_mul_eq_one (⟨((u⁻¹ : Sˣ) : S), huinv⟩ : FixedPoints.subring S G)
  apply Subtype.ext
  change (x : S) * ((u⁻¹ : Sˣ) : S) = 1
  rw [← hu, Units.mul_inv]

/-- In particular the original quotient germ's fixed ring inherits locality,
without requiring finiteness or invertibility of the group order. -/
theorem fixedRing_isLocalRing (G S : Type*) [Group G] [CommRing S]
    [IsLocalRing S] [MulSemiringAction G S] : IsLocalRing (FixedPoints.subring S G) :=
  (FixedPoints.subring S G).isLocalRing_of_unit
    (fun x hx hunit => (fixedRing_isUnit_iff G S ⟨x, hx⟩).mpr hunit)

end LowDimensionalTopology.Geometry.Teichmuller
