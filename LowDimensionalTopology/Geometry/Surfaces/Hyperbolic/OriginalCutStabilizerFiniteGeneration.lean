/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCutFundamentalGroup
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsLiftCovering
public import Mathlib.Algebra.Group.Equiv.Opposite

/-! # The actual cut stabilizer is finitely generated

The chosen lift is genuinely convex and contractible. Its original quotient
cover identifies the component fundamental group with its exact stabilizer.
Finite generation therefore follows from the compact completed cut, without
the false assertion that all subgroups of finitely generated groups are
finitely generated, and without assuming the piece is a pair of pants.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius DiscreteGroups

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X))

/-- The actual chosen lift of any geodesic-complement component is
contractible; the topology is that of its original sphere carrier. -/
theorem HyperbolicSurfaceModel.geodesicComplement_liftCarrier_contractible
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P) :
    ContractibleSpace (pantsNielsenLiftCarrier M P s) := by
  let C := connectedComponentIn (M.discCover ⁻¹' P) s.val
  let : ContractibleSpace (discFiniteHomeomorph '' C) :=
    (M.disc_geodesicComplement_component_convex L hgeo P hP s).contractibleSpace
      ⟨discFiniteHomeomorph s.val, s.val, mem_connectedComponentIn s.property, rfl⟩
  let : ContractibleSpace C := (discFiniteHomeomorph.isEmbedding.homeomorphImage C).contractibleSpace
  exact (Topology.IsEmbedding.subtypeVal.homeomorphImage C).symm.contractibleSpace

/-- Every actual compact geodesic cut has finitely generated exact
component stabilizer, through monodromy of its original restricted cover. -/
theorem HyperbolicSurfaceModel.geodesicComplement_stabilizer_fg
    (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)
    (hcompact : IsCompact (closure P)) : (pantsNielsenStabilizer M P s).FG := by
  have hgeo' : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _, hq⟩ := hgeo C hC
    exact ⟨q, hq⟩
  obtain ⟨hopen, hconn⟩ := M.geodesicComplement_open_pathConnected L hL hgeo' P hP
  let D := unitDiscMobiusInvariantDomain M.group M.invariant
  let S := pantsOriginalLiftStableSubset M P s
  let := discRiemannSurface.toRiemannAtlas.locallyPathConnectedSpace
  have hSo : IsOpen (pantsNielsenLiftCarrier M P s) :=
    D.isOpen.isOpenMap_subtype_val _
      (hopen.preimage M.discCover_covering.continuous).connectedComponentIn
  let := M.geodesicComplement_liftCarrier_contractible L hgeo' P hP s
  have hSc : IsConnected (pantsNielsenLiftCarrier M P s) :=
    isConnected_iff_connectedSpace.mpr inferInstance
  let B := S.openDomain hSo hSc
  let : ContractibleSpace B.carrier := M.geodesicComplement_liftCarrier_contractible L hgeo' P hP s
  let : SimplyConnectedSpace B.carrier := SimplyConnectedSpace.ofContractible _
  let Q : MobiusDomainQuotient B ≃ₜ P :=
    (S.openDomainQuotientHomeomorph hSo hSc).trans
      ((S.openQuotientHomeomorph (hSo.preimage continuous_subtype_val)).trans
        (((M.homeomorph.image P).trans
          (Homeomorph.setCongr (pantsNielsenLiftCarrier_quotientImage M P s hconn).symm)).symm))
  let π : B.carrier → P := Q ∘ mobiusDomainProjection B
  let : MulAction (pantsNielsenStabilizer M P s) B.carrier := mobiusDomainAction B
  have hp : IsQuotientCoveringMap π (pantsNielsenStabilizer M P s) :=
    (mobiusDomain_noElliptic_covering B
      (S.openDomain_discontinuous M.discontinuous hSo hSc)
      (fun f hf hne => M.no_elliptic f hf.1 hne)).homeomorph_comp Q
  let u : B.carrier := ⟨s.val.val, s.val, mem_connectedComponentIn s.property, rfl⟩
  let E := (hp.fundamentalGroupEquiv (x := π u) ⟨u, rfl⟩).trans
    (MulEquiv.inv' (pantsNielsenStabilizer M P s)).symm
  let := M.geodesicComplement_fundamentalGroup_fg L hL hdis hgeo P hP s hcompact (π u)
  let := Group.fg_of_surjective (f := E.toMonoidHom) E.surjective
  exact (Group.fg_iff_subgroup_fg (pantsNielsenStabilizer M P s)).mp inferInstance

end LowDimensionalTopology.Geometry.Surfaces
