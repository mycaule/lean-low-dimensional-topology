/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSLCoordinateModel
public import LowDimensionalTopology.Geometry.Fuchsian.Nielsen.NielsenCoreConjugation
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups

private theorem nielsenDisc_cast_carrier {H J : Subgroup complexMobiusGroup}
    (he : H = J) (D : FuchsianDisc H) : (he ▸ D : FuchsianDisc J).carrier = D.carrier := by
  cases he
  rfl

private theorem nielsenDisc_cast_region {H J : Subgroup complexMobiusGroup}
    (he : H = J) (D : FuchsianDisc H) (hNE : IsNonElementary H) :
    (he ▸ D : FuchsianDisc J).nielsenRegion (he ▸ hNE) = D.nielsenRegion hNE := by
  cases he
  rfl

/-- The same original projected Nielsen core is retained by an actual
SL change of the whole covering coordinate. Both the new original group
and its original whole-disc Fuchsian domain are constructed, not certified
by a kernel or classification input. -/
theorem HyperbolicSurfaceModel.projected_nielsenRegion_SL_coordinate
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M N : HyperbolicSurfaceModel R) (U : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hcover : ∀ w : ℍ, N.halfPlaneCover w = M.halfPlaneCover (U⁻¹ • w))
    (D : FuchsianDisc M.group) (hD : D.carrier = extendedUnitDisc)
    (hNE : IsNonElementary M.group) :
    ∃ (F : FuchsianDisc N.group) (hNF : IsNonElementary N.group),
      F.carrier = extendedUnitDisc ∧
      N.discCover '' (Subtype.val ⁻¹' F.nielsenRegion hNF) =
        M.discCover '' (Subtype.val ⁻¹' D.nielsenRegion hNE) := by
  classical
  have hgroup := M.group_conjugation_of_halfPlaneCover N U hcover
  let E := D.nielsenConjugate (discCayleyMobius U)
  let hNEE := hNE.conjugation (discCayleyMobius U)
  let F : FuchsianDisc N.group := hgroup.symm ▸ E
  let hNF : IsNonElementary N.group := hgroup.symm ▸ hNEE
  have hFcarrier : F.carrier = E.carrier := nielsenDisc_cast_carrier hgroup.symm E
  have hFregion : F.nielsenRegion hNF = E.nielsenRegion hNEE :=
    nielsenDisc_cast_region hgroup.symm E hNEE
  have hunit : (discCayleyMobius U).val '' extendedUnitDisc = extendedUnitDisc := by
    apply subset_antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact (originalSLDiscHomeomorph_coe U ⟨z, hz⟩) ▸ (originalSLDiscHomeomorph U ⟨z, hz⟩).property
    · intro z hz
      let w := (originalSLDiscHomeomorph U).symm ⟨z, hz⟩
      refine ⟨w.val, w.property, ?_⟩
      exact (originalSLDiscHomeomorph_coe U w).symm.trans
        (congrArg Subtype.val ((originalSLDiscHomeomorph U).apply_symm_apply ⟨z, hz⟩))
  have hFdisc : F.carrier = extendedUnitDisc := by
    rw [hFcarrier, FuchsianDisc.nielsenConjugate_carrier, hD, hunit]
  have hregion : (discCayleyMobius U).val '' D.nielsenRegion hNE = F.nielsenRegion hNF :=
    (nielsenRegion_conjugation_image D hNE (discCayleyMobius U)).trans hFregion.symm
  have hproj : N.discCover '' (Subtype.val ⁻¹' F.nielsenRegion hNF) =
      M.discCover '' (Subtype.val ⁻¹' D.nielsenRegion hNE) := by
    apply subset_antisymm
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨v, hv, hvz⟩ := hregion.symm ▸ hz
      have hvD : v ∈ extendedUnitDisc := hD ▸ (D.nielsenRegion_properties hNE).1 hv
      let w : extendedUnitDisc := ⟨v, hvD⟩
      have hez : originalSLDiscHomeomorph U w = z :=
        Subtype.ext ((originalSLDiscHomeomorph_coe U w).trans hvz)
      refine ⟨w, hv, ?_⟩
      rw [← hez]
      exact (M.discCover_coordinate_square N U hcover w).symm
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨originalSLDiscHomeomorph U z, ?_, M.discCover_coordinate_square N U hcover z⟩
      change (originalSLDiscHomeomorph U z).val ∈ F.nielsenRegion hNF
      rw [← hregion]
      exact ⟨z.val, hz, (originalSLDiscHomeomorph_coe U z).symm⟩
  exact ⟨F, hNF, hFdisc, hproj⟩

end LowDimensionalTopology.Geometry.Surfaces
