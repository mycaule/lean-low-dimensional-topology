module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsLiftConvexity
public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.Contractible

/-! The actual chosen lift of an original geodesic pair of pants is contractible.
The statements refer to the component and sphere carrier already used by its
original Nielsen extension. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X)

/-- Every chosen original half-plane lift contracts in its actual topology. -/
theorem IsHyperbolicPairOfPants.halfPlane_component_contractible
    (hP : IsHyperbolicPairOfPants M P) (z : M.halfPlaneCover ⁻¹' P) :
    ContractibleSpace (connectedComponentIn (M.halfPlaneCover ⁻¹' P) z.val) :=
  (hP.halfPlane_component_hConvex M P z).contractibleSpace
    ⟨z.val, mem_connectedComponentIn z.property⟩

/-- The original selected disk component is contractible, before taking any quotient. -/
theorem IsHyperbolicPairOfPants.disc_component_contractible
    (hP : IsHyperbolicPairOfPants M P) (z : M.discCover ⁻¹' P) :
    ContractibleSpace (connectedComponentIn (M.discCover ⁻¹' P) z.val) := by
  let C := connectedComponentIn (M.discCover ⁻¹' P) z.val
  let : ContractibleSpace (discFiniteHomeomorph '' C) :=
    (hP.disc_component_convex M P z).contractibleSpace
      ⟨discFiniteHomeomorph z.val, z.val, mem_connectedComponentIn z.property, rfl⟩
  exact (discFiniteHomeomorph.isEmbedding.homeomorphImage C).contractibleSpace

/-- The actual sphere carrier used by the original stabilizer is contractible as well. -/
theorem IsHyperbolicPairOfPants.liftCarrier_contractible
    (hP : IsHyperbolicPairOfPants M P) (z : M.discCover ⁻¹' P) :
    ContractibleSpace (pantsNielsenLiftCarrier M P z) := by
  let C := connectedComponentIn (M.discCover ⁻¹' P) z.val
  let := hP.disc_component_contractible M P z
  exact (Topology.IsEmbedding.subtypeVal.homeomorphImage C).symm.contractibleSpace

/-- No universal-cover assumption is needed for the original chosen lift. -/
theorem IsHyperbolicPairOfPants.liftCarrier_simplyConnected
    (hP : IsHyperbolicPairOfPants M P) (z : M.discCover ⁻¹' P) :
    SimplyConnectedSpace (pantsNielsenLiftCarrier M P z) := by
  let := hP.liftCarrier_contractible M P z
  infer_instance

/-- The chosen lift is a genuine open subdomain of the original Riemann sphere. -/
theorem IsHyperbolicPairOfPants.liftCarrier_isOpen
    (hP : IsHyperbolicPairOfPants M P) (z : M.discCover ⁻¹' P) :
    IsOpen (pantsNielsenLiftCarrier M P z) := by
  let := discRiemannSurface.toRiemannAtlas.locallyPathConnectedSpace
  exact (unitDiscMobiusInvariantDomain M.group M.invariant).isOpen.isOpenMap_subtype_val _
    (hP.1.preimage M.discCover_covering.continuous).connectedComponentIn

/-- The same sphere carrier is nonempty and connected. -/
theorem IsHyperbolicPairOfPants.liftCarrier_isConnected
    (hP : IsHyperbolicPairOfPants M P) (z : M.discCover ⁻¹' P) :
    IsConnected (pantsNielsenLiftCarrier M P z) := by
  let := hP.liftCarrier_simplyConnected M P z
  exact isConnected_iff_connectedSpace.mpr inferInstance

end LowDimensionalTopology.Geometry.Surfaces
