/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNWholeDeckEquiv
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsCutFiber
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsNielsenExtension
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsNielsenExtension
public import LowDimensionalTopology.Statements.Teichmuller.OriginalFNTwistPhaseAnalytic

/-! Every actual universal-cover chamber is a deck translate of exactly
one of the original indexed pants lifts. No finite-orbit census or chamber
representative is required from the caller. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius DiscreteGroups
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ} {inc : OriginalFNCuffIncidence g}
local instance : MulAction M.group extendedUnitDisc :=
  mobiusDomainAction (unitDiscMobiusInvariantDomain M.group M.invariant)
local instance : ContinuousConstSMul M.group extendedUnitDisc :=
  mobiusDomainContinuousConstSMul (unitDiscMobiusInvariantDomain M.group M.invariant)

/-- The literal chosen universal-cover component of an indexed original
pants, retaining its original seed. -/
def OriginalFNRealization.discPantsLift (D : OriginalFNRealization M inc)
    (a : Fin (2 * g - 2)) : Set extendedUnitDisc :=
  connectedComponentIn (M.discCover ⁻¹' (D.component a).val) (D.pants a).seed.val

/-- Its actual whole-cover projection is the entire indexed component. -/
theorem OriginalFNRealization.discPantsLift_projection_image
    (D : OriginalFNRealization M inc) (a : Fin (2 * g - 2)) :
    M.discCover '' D.discPantsLift a = (D.component a).val := by
  have hgeo : ∀ T ∈ range (fun j => range (D.cuff j).curve),
      ∃ q : OriginalClosedGeodesic M, range q.curve = T := by
    rintro T ⟨j, rfl⟩
    exact ⟨D.cuff j, rfl⟩
  exact discCover_component_image M (D.component a).val
    (M.geodesicComplement_open_pathConnected _ (Set.finite_range _) hgeo
      (D.component a).val (D.component a).property).2 (D.pants a).seed

/-- Every ALL-actual disc chamber is a genuine deck translate of one
of the reference indexed pants lifts, before taking any stabilizer quotient. -/
theorem OriginalFNRealization.all_disc_chambers_are_pants_translates
    (D : OriginalFNRealization M inc) (C : Set extendedUnitDisc)
    (hC : ∃ v ∈ (M.discCover ⁻¹' ⋃₀ range (fun j => range (D.cuff j).curve))ᶜ,
      connectedComponentIn (M.discCover ⁻¹' ⋃₀ range (fun j => range (D.cuff j).curve))ᶜ v = C) :
    ∃ (a : Fin (2 * g - 2)) (γ : M.group),
      (fun u : extendedUnitDisc => γ • u) '' D.discPantsLift a = C := by
  obtain ⟨v, hv, hvC⟩ := hC
  let L := range (fun j => range (D.cuff j).curve)
  let P : {P : Set X // P ∈ geodesicComplementComponents L} :=
    ⟨connectedComponentIn (⋃₀ L)ᶜ (M.discCover v), M.discCover v, hv, rfl⟩
  let a := D.component.symm P
  have hDa : (D.component a).val = P.val := congrArg Subtype.val (D.component.apply_symm_apply P)
  have hvP : M.discCover v ∈ (D.component a).val := by
    rw [hDa]
    exact mem_connectedComponentIn hv
  obtain ⟨w, hw, hwv⟩ := (D.discPantsLift_projection_image a).symm ▸ hvP
  obtain ⟨γ, hγw⟩ := (M.discCover_eq_iff_exists_smul w v).mp hwv
  let e : extendedUnitDisc ≃ₜ extendedUnitDisc := Homeomorph.smul γ
  have hs : (D.pants a).seed.val ∈ (M.discCover ⁻¹' ⋃₀ L)ᶜ := by
    obtain ⟨y, hy, hcomp⟩ := (D.component a).property
    have hseed := (D.pants a).seed.property
    have hseed' : M.discCover (D.pants a).seed.val ∈ (D.component a).val := hseed
    have hm := Eq.mp (congrArg (fun T : Set X => M.discCover (D.pants a).seed.val ∈ T)
      hcomp.symm) hseed'
    exact connectedComponentIn_subset (⋃₀ L)ᶜ y hm
  have hfull : D.discPantsLift a =
      connectedComponentIn (M.discCover ⁻¹' ⋃₀ L)ᶜ (D.pants a).seed.val :=
    M.geodesicComplement_chosenLift_eq_full_component L (D.component a).val
      (D.component a).property (D.pants a).seed
  have htranslate : e '' D.discPantsLift a =
      connectedComponentIn (M.discCover ⁻¹' ⋃₀ L)ᶜ (γ • (D.pants a).seed.val) := by
    have heK : e '' (M.discCover ⁻¹' ⋃₀ L)ᶜ = (M.discCover ⁻¹' ⋃₀ L)ᶜ :=
      M.discCut_image_compl L γ
    rw [hfull, e.image_connectedComponentIn hs, heK]
    rfl
  have hvimage : v ∈ e '' D.discPantsLift a := ⟨w, hw, hγw⟩
  exact ⟨a, γ, htranslate.trans
    ((connectedComponentIn_eq (htranslate ▸ hvimage)).trans hvC)⟩

/-- Two equal actual translated chambers retain the SAME original pants
index. Distinct labels are never merged when representatives are selected. -/
theorem OriginalFNRealization.discPantsLift_orbit_label_unique
    (D : OriginalFNRealization M inc) (a b : Fin (2 * g - 2)) (γ δ : M.group)
    (h : (fun u : extendedUnitDisc => γ • u) '' D.discPantsLift a =
      (fun u : extendedUnitDisc => δ • u) '' D.discPantsLift b) : a = b := by
  have hproj (i : Fin (2 * g - 2)) (η : M.group) :
      M.discCover '' ((fun u : extendedUnitDisc => η • u) '' D.discPantsLift i) =
        (D.component i).val := by
    rw [image_image]
    convert D.discPantsLift_projection_image i using 1
    congr 1
    funext u
    exact M.discCover_smul η u
  have he := congrArg (fun S => M.discCover '' S) h
  rw [hproj, hproj] at he
  exact D.component.injective (Subtype.ext he)

end LowDimensionalTopology.Geometry.Teichmuller
