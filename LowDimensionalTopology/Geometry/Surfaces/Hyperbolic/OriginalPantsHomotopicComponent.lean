/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.Covering.HomotopicIdentityLift
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsNielsenRecognition

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian
variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R)
local instance homotopicComponentDiscAction : MulAction M.group extendedUnitDisc :=
  mobiusDomainAction (unitDiscMobiusInvariantDomain M.group M.invariant)
local instance homotopicComponentDiscContinuous : ContinuousConstSMul M.group extendedUnitDisc :=
  mobiusDomainContinuousConstSMul (unitDiscMobiusInvariantDomain M.group M.invariant)

/-- The actual homotopy-to-identity lift commutes with each element of the
same original concrete disc group. -/
theorem HyperbolicSurfaceModel.exists_equivariant_disc_lift_homotopy_of_homotopic_id
    (h : X ≃ₜ X)
    (hhom : ContinuousMap.Homotopic (ContinuousMap.ofClass h) (ContinuousMap.id X)) :
    ∃ F : extendedUnitDisc ≃ₜ extendedUnitDisc,
      ∃ T : ContinuousMap.Homotopy (ContinuousMap.id extendedUnitDisc) (ContinuousMap.ofClass F),
      (∀ u, M.discCover (F u) = h (M.discCover u)) ∧
      ∀ (t : I) (a : M.group) u, T (t, a • u) = a • T (t, u) := by
  let : ConnectedSpace extendedUnitDisc := discRiemannSurface.connectedSpace
  have hdeck (a : M.group) (u : extendedUnitDisc) : M.discCover (a • u) = M.discCover u :=
    congrArg M.homeomorph.symm
      (mobiusDomainProjection_smul (unitDiscMobiusInvariantDomain M.group M.invariant) a u)
  have hfiber (u v : extendedUnitDisc) :
      M.discCover u = M.discCover v ↔ ∃ a : M.group, a • u = v := by
    constructor
    · intro huv
      exact MulAction.mem_orbit_iff.mp
        (MulAction.orbitRel_apply.mp (Quotient.exact (M.homeomorph.symm.injective huv.symm)))
    · rintro ⟨a, rfl⟩
      exact (hdeck a u).symm
  exact Auxiliary.Topology.exists_equivariant_homeomorph_lift_homotopy_of_homotopic_id
    M.discCover M.discCover_covering M.discCover_surjective hdeck hfiber h hhom

/-- The endpoint of the same genuinely equivariant lifted homotopy. -/
theorem HyperbolicSurfaceModel.exists_equivariant_disc_lift_of_homotopic_id
    (h : X ≃ₜ X)
    (hhom : ContinuousMap.Homotopic (ContinuousMap.ofClass h) (ContinuousMap.id X)) :
    ∃ F : extendedUnitDisc ≃ₜ extendedUnitDisc,
      (∀ u, M.discCover (F u) = h (M.discCover u)) ∧
      ∀ (a : M.group) u, F (a • u) = a • F u := by
  obtain ⟨F, T, hF, hT⟩ := M.exists_equivariant_disc_lift_homotopy_of_homotopic_id h hhom
  refine ⟨F, hF, ?_⟩
  intro a u
  simpa only [T.apply_one, ContinuousMap.coe_ofClass] using hT 1 a u

/-- Membership of the concrete sphere stabilizer is exactly preservation
of the actual chosen component under the same original disc action. -/
theorem mem_pantsStabilizer_iff_component_image
    (P : Set X) (z : M.discCover ⁻¹' P) (a : M.group) :
    a.val ∈ pantsNielsenStabilizer M P z ↔
      (fun u : extendedUnitDisc => a • u) '' connectedComponentIn (M.discCover ⁻¹' P) z.val =
        connectedComponentIn (M.discCover ⁻¹' P) z.val := by
  let C := connectedComponentIn (M.discCover ⁻¹' P) z.val
  have him : Subtype.val '' ((fun u : extendedUnitDisc => a • u) '' C) =
      a.val.val '' (Subtype.val '' C) := by
    rw [image_image, image_image]
    rfl
  constructor
  · intro ha
    apply Subtype.val_injective.image_injective
    exact him.trans ha.2
  · intro ha
    refine ⟨a.property, ?_⟩
    change a.val.val '' (Subtype.val '' C) = Subtype.val '' C
    exact him.symm.trans (congrArg (fun V : Set extendedUnitDisc => Subtype.val '' V) ha)

private theorem nielsenCore_eq_of_same_group
    {H K : Subgroup complexMobiusGroup}
    (D : UnitDiscFuchsianGroup H) (E : UnitDiscFuchsianGroup K)
    (hD : DiscreteGroups.IsNonElementary H) (hE : DiscreteGroups.IsNonElementary K)
    (h : H = K) :
    (fuchsianNielsenCore D hD : Set extendedUnitDisc) = fuchsianNielsenCore E hE := by
  subst K
  cases D
  cases E
  rfl

/-- Equivariance transports the exact component stabilizer without changing
any concrete element of the original group. -/
theorem pantsStabilizer_eq_of_equivariant_component_image
    (P Q : Set X) (z : M.discCover ⁻¹' P) (w : M.discCover ⁻¹' Q)
    (F : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hF : ∀ (a : M.group) u, F (a • u) = a • F u)
    (hC : F '' connectedComponentIn (M.discCover ⁻¹' P) z.val =
      connectedComponentIn (M.discCover ⁻¹' Q) w.val) :
    pantsNielsenStabilizer M P z = pantsNielsenStabilizer M Q w := by
  let C := connectedComponentIn (M.discCover ⁻¹' P) z.val
  let D := connectedComponentIn (M.discCover ⁻¹' Q) w.val
  have himages (a : M.group) (V : Set extendedUnitDisc) :
      (fun u : extendedUnitDisc => a • u) '' (F '' V) =
        F '' ((fun u : extendedUnitDisc => a • u) '' V) := by
    rw [image_image, image_image]
    congr 1
    funext u
    exact (hF a u).symm
  apply Subgroup.ext
  intro b
  by_cases hb : b ∈ M.group
  · let a : M.group := ⟨b, hb⟩
    change a.val ∈ pantsNielsenStabilizer M P z ↔ a.val ∈ pantsNielsenStabilizer M Q w
    rw [mem_pantsStabilizer_iff_component_image, mem_pantsStabilizer_iff_component_image]
    change (fun u : extendedUnitDisc => a • u) '' C = C ↔
      (fun u : extendedUnitDisc => a • u) '' D = D
    constructor
    · intro hc
      calc
        (fun u : extendedUnitDisc => a • u) '' D =
            (fun u : extendedUnitDisc => a • u) '' (F '' C) := congrArg _ hC.symm
        _ = F '' ((fun u : extendedUnitDisc => a • u) '' C) := himages a C
        _ = F '' C := congrArg (fun V : Set extendedUnitDisc => F '' V) hc
        _ = D := hC
    · intro hd
      apply F.injective.image_injective
      calc
        F '' ((fun u : extendedUnitDisc => a • u) '' C) =
            (fun u : extendedUnitDisc => a • u) '' (F '' C) := (himages a C).symm
        _ = (fun u : extendedUnitDisc => a • u) '' D := congrArg _ hC
        _ = D := hd
        _ = F '' C := hC.symm
  · exact ⟨fun h => False.elim (hb h.1), fun h => False.elim (hb h.1)⟩

/-- For actual original pants, a commuting lift identifies the two selected
components as the SAME genuine Nielsen core of the SAME concrete group. -/
theorem pants_components_eq_of_equivariant_disc_lift
    (P Q : Set X) (hP : IsHyperbolicPairOfPants M P) (hQ : IsHyperbolicPairOfPants M Q)
    (h : X ≃ₜ X) (hPQ : h '' P = Q)
    (F : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hsquare : ∀ u, M.discCover (F u) = h (M.discCover u))
    (hequiv : ∀ (a : M.group) u, F (a • u) = a • F u)
    (z : M.discCover ⁻¹' P) :
    ∃ w : M.discCover ⁻¹' Q, w.val = F z.val ∧
      connectedComponentIn (M.discCover ⁻¹' P) z.val =
        connectedComponentIn (M.discCover ⁻¹' Q) w.val := by
  let w : M.discCover ⁻¹' Q := ⟨F z.val, by
    change M.discCover (F z.val) ∈ Q
    rw [hsquare, ← hPQ]
    exact mem_image_of_mem h z.property⟩
  have hpre : F '' (M.discCover ⁻¹' P) = M.discCover ⁻¹' Q := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      change M.discCover (F v) ∈ Q
      rw [hsquare, ← hPQ]
      exact mem_image_of_mem h hv
    · intro hu
      refine ⟨F.symm u, ?_, F.apply_symm_apply u⟩
      have he : h (M.discCover (F.symm u)) ∈ h '' P := by
        rw [hPQ, ← hsquare, F.apply_symm_apply]
        exact hu
      exact h.injective.mem_set_image.mp he
  have hC : F '' connectedComponentIn (M.discCover ⁻¹' P) z.val =
      connectedComponentIn (M.discCover ⁻¹' Q) w.val := by
    rw [F.image_connectedComponentIn z.property, hpre]
  have hgroup := pantsStabilizer_eq_of_equivariant_component_image M P Q z w F hequiv hC
  have hcore := nielsenCore_eq_of_same_group
    (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M P z))
    (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M Q w))
    (pantsNielsenStabilizer_nonElementary M P z hP)
    (pantsNielsenStabilizer_nonElementary M Q w hQ) hgroup
  refine ⟨w, rfl, ?_⟩
  rw [pantsOriginalLift_eq_nielsenCore M P z hP, pantsOriginalLift_eq_nielsenCore M Q w hQ]
  exact hcore

/-- Equality of the actual selected lifts forces inclusion on the original
surface, without replacing either projection by an abstract quotient. -/
theorem pants_subset_of_equivariant_disc_lift
    (P Q : Set X) (hP : IsHyperbolicPairOfPants M P) (hQ : IsHyperbolicPairOfPants M Q)
    (h : X ≃ₜ X) (hPQ : h '' P = Q)
    (F : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hsquare : ∀ u, M.discCover (F u) = h (M.discCover u))
    (hequiv : ∀ (a : M.group) u, F (a • u) = a • F u) : P ⊆ Q := by
  intro x hx
  obtain ⟨u, hu⟩ := M.discCover_surjective x
  let z : M.discCover ⁻¹' P := ⟨u, by change M.discCover u ∈ P; rwa [hu]⟩
  obtain ⟨w, _hw, hC⟩ :=
    pants_components_eq_of_equivariant_disc_lift M P Q hP hQ h hPQ F hsquare hequiv z
  have hz := mem_connectedComponentIn z.property
  rw [hC] at hz
  have hmem := connectedComponentIn_subset (M.discCover ⁻¹' Q) w.val hz
  change M.discCover u ∈ Q at hmem
  rwa [hu] at hmem

/-- A homeomorphism homotopic to the identity cannot move an actual
geodesic pants component to a different actual geodesic pants component.
The full equivariant lift and exact-stabilizer identification are produced. -/
theorem IsHyperbolicPairOfPants.eq_of_homotopic_image
    {P Q : Set X} (hP : IsHyperbolicPairOfPants M P) (hQ : IsHyperbolicPairOfPants M Q)
    (h : X ≃ₜ X)
    (hhom : ContinuousMap.Homotopic (ContinuousMap.ofClass h) (ContinuousMap.id X))
    (hPQ : h '' P = Q) : P = Q := by
  obtain ⟨F, hsquare, hequiv⟩ := M.exists_equivariant_disc_lift_of_homotopic_id h hhom
  have hQP : h.symm '' Q = P := by
    rw [← hPQ, image_image]
    simp only [h.symm_apply_apply, image_id']
  have hinverse (u : extendedUnitDisc) :
      M.discCover (F.symm u) = h.symm (M.discCover u) := by
    apply h.injective
    rw [h.apply_symm_apply, ← hsquare, F.apply_symm_apply]
  have hequiv_inverse (a : M.group) (u : extendedUnitDisc) :
      F.symm (a • u) = a • F.symm u := by
    apply F.injective
    rw [F.apply_symm_apply, hequiv, F.apply_symm_apply]
  exact subset_antisymm
    (pants_subset_of_equivariant_disc_lift M P Q hP hQ h hPQ F hsquare hequiv)
    (pants_subset_of_equivariant_disc_lift M Q P hQ hP h.symm hQP F.symm hinverse hequiv_inverse)

end LowDimensionalTopology.Geometry.Surfaces
