/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPantsLiftStabilizer

/-! Comparisons of the two actual stabilizer generators on each indexed
pants produce comparisons on ALL actual lifted chambers. Their full deck
equivariance is proved, not added as a compatibility field. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Pointwise
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius DiscreteGroups
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ} {inc : OriginalFNCuffIncidence g}
local instance : MulAction M.group extendedUnitDisc :=
  mobiusDomainAction (unitDiscMobiusInvariantDomain M.group M.invariant)
local instance : ContinuousConstSMul M.group extendedUnitDisc :=
  mobiusDomainContinuousConstSMul (unitDiscMobiusInvariantDomain M.group M.invariant)

/-- ALL actual cut chambers, with no restriction to chosen representatives. -/
def OriginalFNRealization.DiscCutChamber (D : OriginalFNRealization M inc) : Type :=
  {C : Set extendedUnitDisc //
    ∃ v ∈ (M.discCover ⁻¹' ⋃₀ range (fun j => range (D.cuff j).curve))ᶜ,
      connectedComponentIn (M.discCover ⁻¹' ⋃₀ range (fun j => range (D.cuff j).curve))ᶜ v = C}

/-- The true full source deck action on an actual whole chamber. -/
def OriginalFNRealization.translateDiscCutChamber
    (D : OriginalFNRealization M inc) (γ : M.group) (C : D.DiscCutChamber) :
    D.DiscCutChamber := by
  let K := (M.discCover ⁻¹' ⋃₀ range (fun j => range (D.cuff j).curve))ᶜ
  let e : extendedUnitDisc ≃ₜ extendedUnitDisc := Homeomorph.smul γ
  have he : e '' K = K := M.discCut_image_compl _ γ
  refine ⟨e '' C.val, ?_⟩
  obtain ⟨v, hv, hvC⟩ := C.property
  have hvK : v ∈ K := hv
  have hev : e v ∈ K := he ▸ mem_image_of_mem e hvK
  refine ⟨e v, hev, ?_⟩
  rw [← hvC, e.image_connectedComponentIn hv, he]

/-- From the actual two-generator peripheral comparisons, construct the
ALL-chamber assignment with representative independence and full source
deck equivariance. No all-chamber comparison or equivariance is an input. -/
theorem OriginalFNRealization.exists_all_disc_chamber_comparisons
    (D : OriginalFNRealization M inc)
    (b : ∀ a, FreeGroupBasis (Fin 2)
      (pantsNielsenStabilizer M (D.component a).val (D.pants a).seed))
    (τ : M.group →* complexMobiusGroup) (C : Fin (2 * g - 2) → complexMobiusGroup)
    (hpair : ∀ a i, C a * (b a i).val * (C a)⁻¹ =
      τ ⟨(b a i).val, (b a i).property.1⟩) :
    ∃ f : D.DiscCutChamber → complexMobiusGroup,
      (∀ (U : D.DiscCutChamber) (a : Fin (2 * g - 2)) (γ : M.group),
        (fun u : extendedUnitDisc => γ • u) '' D.discPantsLift a = U.val →
        f U = τ γ * C a * γ.val⁻¹) ∧
      ∀ (γ : M.group) (U : D.DiscCutChamber),
        f (D.translateDiscCutChamber γ U) = τ γ * f U * γ.val⁻¹ := by
  classical
  have horbit (U : D.DiscCutChamber) := D.all_disc_chambers_are_pants_translates U.val U.property
  choose a rep hrep using horbit
  let f := fun U : D.DiscCutChamber => τ (rep U) * C (a U) * (rep U).val⁻¹
  have hf (U : D.DiscCutChamber) (i : Fin (2 * g - 2)) (γ : M.group)
      (hγ : (fun u : extendedUnitDisc => γ • u) '' D.discPantsLift i = U.val) :
      f U = τ γ * C i * γ.val⁻¹ := by
    have hai : a U = i := D.discPantsLift_orbit_label_unique (a U) i (rep U) γ
      ((hrep U).trans hγ.symm)
    have hrep' : (fun u : extendedUnitDisc => rep U • u) '' D.discPantsLift i = U.val := by
      simpa only [hai] using hrep U
    have hmem := chamber_translate_difference_mem_stabilizer (D.discPantsLift i) (rep U) γ
      (hrep'.trans hγ.symm)
    have hb (j : Fin 2) : C i * M.group.subtype (D.discPantsLift_basis i (b i) j).val * (C i)⁻¹ =
        τ (D.discPantsLift_basis i (b i) j).val := hpair i j
    change τ (rep U) * C (a U) * (rep U).val⁻¹ = _
    rw [hai]
    exact peripheral_orbit_comparison_eq_of_stabilizer
      (MulAction.stabilizer M.group (D.discPantsLift i))
      (D.discPantsLift_basis i (b i)) M.group.subtype τ (C i) hb (rep U) γ hmem
  refine ⟨f, hf, ?_⟩
  intro γ U
  have he : (fun u : extendedUnitDisc => (γ * rep U) • u) '' D.discPantsLift (a U) =
      (D.translateDiscCutChamber γ U).val := by
    change _ = (fun u : extendedUnitDisc => γ • u) '' U.val
    rw [← hrep U, image_image]
    congr 1
  rw [hf (D.translateDiscCutChamber γ U) (a U) (γ * rep U) he, hf U (a U) (rep U) (hrep U),
    map_mul, Subgroup.coe_mul, mul_inv_rev]
  group

end LowDimensionalTopology.Geometry.Teichmuller
