/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAllChamberComparisons
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalDiscGeodesicCutChamberPropagation

/-! Actual chamber comparisons assemble into a single whole-group
conjugacy once their genuine adjacent closures agree. This last adjacency
obligation is explicit, rather than inferred from unmarked gluing. -/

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

/-- The original chosen pants lift is one of the actual full cut
chambers, with its original seed retained. -/
def OriginalFNRealization.baseDiscCutChamber
    (D : OriginalFNRealization M inc) (a : Fin (2 * g - 2)) : D.DiscCutChamber := by
  let L := range (fun j => range (D.cuff j).curve)
  have hs : (D.pants a).seed.val ∈ (M.discCover ⁻¹' ⋃₀ L)ᶜ := by
    obtain ⟨y, hy, hcomp⟩ := (D.component a).property
    have hseed : M.discCover (D.pants a).seed.val ∈ (D.component a).val :=
      (D.pants a).seed.property
    have hm := Eq.mp (congrArg (fun T : Set X => M.discCover (D.pants a).seed.val ∈ T)
      hcomp.symm) hseed
    exact connectedComponentIn_subset (⋃₀ L)ᶜ y hm
  exact ⟨D.discPantsLift a, (D.pants a).seed.val, hs,
    (M.geodesicComplement_chosenLift_eq_full_component L (D.component a).val
      (D.component a).property (D.pants a).seed).symm⟩

/-- Actual peripheral comparisons on all indexed pants give one
conjugacy of the entire deck group if their translated comparisons agree
on intersecting actual closed chambers. The latter geometric adjacency
condition is explicit and is not claimed to follow from circle phases. -/
theorem OriginalFNRealization.exists_full_deck_conjugacy_of_adjacent_pants_comparisons
    (D : OriginalFNRealization M inc) (hg : 1 < g)
    (b : ∀ a, FreeGroupBasis (Fin 2)
      (pantsNielsenStabilizer M (D.component a).val (D.pants a).seed))
    (τ : M.group →* complexMobiusGroup) (C : Fin (2 * g - 2) → complexMobiusGroup)
    (hpair : ∀ a i, C a * (b a i).val * (C a)⁻¹ =
      τ ⟨(b a i).val, (b a i).property.1⟩)
    (hadj : ∀ (a d : Fin (2 * g - 2)) (γ δ : M.group),
      (closure ((fun u : extendedUnitDisc => γ • u) '' D.discPantsLift a) ∩
        closure ((fun u : extendedUnitDisc => δ • u) '' D.discPantsLift d)).Nonempty →
      τ γ * C a * γ.val⁻¹ = τ δ * C d * δ.val⁻¹) :
    ∃ A : complexMobiusGroup, (∀ a, A = C a) ∧
      ∀ γ : M.group, A * γ.val * A⁻¹ = τ γ := by
  obtain ⟨f, hf, hequiv⟩ := D.exists_all_disc_chamber_comparisons b τ C hpair
  let L := range (fun j => range (D.cuff j).curve)
  have hgeo : ∀ T ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = T := by
    rintro T ⟨j, rfl⟩
    exact ⟨D.cuff j, D.simple j, rfl⟩
  have hconst (U V : D.DiscCutChamber) : f U = f V := by
    apply M.discGeodesicCutChambers_const_of_closure_intersection L (finite_range _)
      D.decomposing.1.2 hgeo f ?_ U V
    intro W Z hmeet
    obtain ⟨a, γ, hγ⟩ := D.all_disc_chambers_are_pants_translates W.val W.property
    obtain ⟨d, δ, hδ⟩ := D.all_disc_chambers_are_pants_translates Z.val Z.property
    rw [hf W a γ hγ, hf Z d δ hδ]
    exact hadj a d γ δ (by rwa [hγ, hδ])
  let a : Fin (2 * g - 2) := ⟨0, by omega⟩
  let U := D.baseDiscCutChamber a
  have hbase (d : Fin (2 * g - 2)) : f (D.baseDiscCutChamber d) = C d := by
    have he : (fun u : extendedUnitDisc => (1 : M.group) • u) '' D.discPantsLift d =
        (D.baseDiscCutChamber d).val := by
      simp only [one_smul, image_id']
      rfl
    simpa only [map_one, Subgroup.coe_one, inv_one, one_mul, mul_one] using
      hf (D.baseDiscCutChamber d) d 1 he
  refine ⟨f U, fun d => (hconst U (D.baseDiscCutChamber d)).trans (hbase d), fun γ => ?_⟩
  have h : τ γ * f U * γ.val⁻¹ = f U :=
    (hequiv γ U).symm.trans (hconst (D.translateDiscCutChamber γ U) U)
  calc
    f U * γ.val * (f U)⁻¹ = (τ γ * f U * γ.val⁻¹) * γ.val * (f U)⁻¹ := by rw [h]
    _ = τ γ := by group

end LowDimensionalTopology.Geometry.Teichmuller
