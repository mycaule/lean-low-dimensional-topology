module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsLiftTopology

/-! The original chosen lift is a universal quotient cover of the same original
pair of pants. Mathlib's monodromy identifies its fundamental group with the
opposite of the exact original component stabilizer. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius DiscreteGroups

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P)
local notation "D" => unitDiscMobiusInvariantDomain M.group M.invariant
local notation "S" => pantsNielsenLiftCarrier M P z

/-- The actual sphere carrier, with its already-proved separation of original translates. -/
def pantsOriginalLiftStableSubset : MobiusStableSubset D :=
  ⟨S, pantsNielsenLiftCarrier_subset M P z, pantsNielsenLiftCarrier_stable M P z⟩

local notation "S₀" => pantsOriginalLiftStableSubset M P z

/-- The same chosen lift is an open connected domain for its exact original stabilizer. -/
def pantsOriginalLiftDomain (hP : IsHyperbolicPairOfPants M P) :
    MobiusInvariantDomain (pantsNielsenStabilizer M P z) :=
  (S₀).openDomain (hP.liftCarrier_isOpen M P z) (hP.liftCarrier_isConnected M P z)

/-- No new discontinuity hypothesis is introduced on the selected lift. -/
theorem pantsOriginalLiftDomain_discontinuous (hP : IsHyperbolicPairOfPants M P) :
    IsMobiusDiscontinuousOn (pantsNielsenStabilizer M P z)
      (pantsOriginalLiftDomain M P z hP).carrier :=
  (S₀).openDomain_discontinuous M.discontinuous
    (hP.liftCarrier_isOpen M P z) (hP.liftCarrier_isConnected M P z)

/-- Its genuine orbit quotient is the given pants with the inherited topology. -/
def pantsOriginalLiftQuotientHomeomorph (hP : IsHyperbolicPairOfPants M P) :
    MobiusDomainQuotient (pantsOriginalLiftDomain M P z hP) ≃ₜ P :=
  ((S₀).openDomainQuotientHomeomorph
    (hP.liftCarrier_isOpen M P z) (hP.liftCarrier_isConnected M P z)).trans
    (((S₀).openQuotientHomeomorph
      ((hP.liftCarrier_isOpen M P z).preimage continuous_subtype_val)).trans
      (((M.homeomorph.image P).trans
        (Homeomorph.setCongr (pantsNielsenLiftCarrier_quotientImage M P z hP.isPathConnected).symm)).symm))

/-- The universal projection is the original cover restricted to the chosen lift. -/
def pantsOriginalLiftProjection (hP : IsHyperbolicPairOfPants M P) : S → P :=
  pantsOriginalLiftQuotientHomeomorph M P z hP ∘
    mobiusDomainProjection (pantsOriginalLiftDomain M P z hP)

theorem pantsOriginalLiftProjection_coe (hP : IsHyperbolicPairOfPants M P) (u : S) :
    (pantsOriginalLiftProjection M P z hP u).val =
      M.discCover ⟨u.val, pantsNielsenLiftCarrier_subset M P z u.property⟩ := rfl

/-- The actual selected-lift projection is a quotient cover by its exact stabilizer. -/
theorem pantsOriginalLiftProjection_isQuotientCoveringMap (hP : IsHyperbolicPairOfPants M P) :
    letI : MulAction (pantsNielsenStabilizer M P z) S :=
      mobiusDomainAction (pantsOriginalLiftDomain M P z hP)
    IsQuotientCoveringMap (pantsOriginalLiftProjection M P z hP) (pantsNielsenStabilizer M P z) := by
  let B := pantsOriginalLiftDomain M P z hP
  have hp := mobiusDomain_noElliptic_covering B
    (pantsOriginalLiftDomain_discontinuous M P z hP)
    (fun f hf hne => M.no_elliptic f hf.1 hne)
  exact hp.homeomorph_comp (pantsOriginalLiftQuotientHomeomorph M P z hP)

/-- The original pants fundamental group is the opposite of the actual component
stabilizer, through monodromy of the literal original restricted projection. -/
def pantsOriginalLiftFundamentalGroupEquiv (hP : IsHyperbolicPairOfPants M P) (u : S) :
    FundamentalGroup P (pantsOriginalLiftProjection M P z hP u) ≃*
      (pantsNielsenStabilizer M P z)ᵐᵒᵖ := by
  let : MulAction (pantsNielsenStabilizer M P z) S :=
    mobiusDomainAction (pantsOriginalLiftDomain M P z hP)
  let := hP.liftCarrier_simplyConnected M P z
  exact (pantsOriginalLiftProjection_isQuotientCoveringMap M P z hP).fundamentalGroupEquiv ⟨u, rfl⟩

end LowDimensionalTopology.Geometry.Surfaces
