/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.UniformizationExactModel
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups.Action

/-- Two actual models of the same original analytic surface, whose entire
half-plane projections differ by the specified SL coordinate, have exactly
the corresponding conjugate original projective groups. -/
theorem HyperbolicSurfaceModel.group_conjugation_of_halfPlaneCover
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M N : HyperbolicSurfaceModel R) (U : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hcover : ∀ w : ℍ, N.halfPlaneCover w = M.halfPlaneCover (U⁻¹ • w)) :
    N.group = Actions.subgroupConjugate (discCayleyMobius U) M.group := by
  classical
  apply Subgroup.ext
  intro f
  constructor
  · intro hf
    obtain ⟨B, hB, hBdeck⟩ := N.exists_deck_matrix_of_disc_group ⟨f, hf⟩
    let C := U⁻¹ * B * U
    have hCdeck (w : ℍ) : M.halfPlaneCover (C • w) = M.halfPlaneCover w := by
      calc
        M.halfPlaneCover (C • w) = N.halfPlaneCover (B • (U • w)) := by
          rw [hcover]
          simp only [C, mul_smul]
        _ = N.halfPlaneCover (U • w) := hBdeck (U • w)
        _ = M.halfPlaneCover w := by rw [hcover, inv_smul_smul]
    have hCm : discCayleyMobius C ∈ M.group := M.cayley_conjugate_mem_group_of_deck C hCdeck
    apply (Actions.mem_subgroupConjugate_iff _ _ _).mpr
    refine ⟨discCayleyMobius C, hCm, ?_⟩
    calc
      discCayleyMobius U * discCayleyMobius C * (discCayleyMobius U)⁻¹ =
          originalDiscPeriodHom (U * C * U⁻¹) := by rw [map_mul, map_mul, map_inv]; rfl
      _ = discCayleyMobius B := congrArg originalDiscPeriodHom (by dsimp only [C]; group)
      _ = f := hB
  · intro hf
    obtain ⟨g, hg, hgf⟩ := (Actions.mem_subgroupConjugate_iff _ _ _).mp hf
    obtain ⟨C, hC, hCdeck⟩ := M.exists_deck_matrix_of_disc_group ⟨g, hg⟩
    let B := U * C * U⁻¹
    have hBdeck (w : ℍ) : N.halfPlaneCover (B • w) = N.halfPlaneCover w := by
      rw [hcover, hcover]
      simp only [B, mul_smul, inv_smul_smul]
      exact hCdeck (U⁻¹ • w)
    have hBm : discCayleyMobius B ∈ N.group := N.cayley_conjugate_mem_group_of_deck B hBdeck
    have hB : discCayleyMobius B = f := by
      change originalDiscPeriodHom (U * C * U⁻¹) = _
      rw [map_mul, map_mul, map_inv]
      change discCayleyMobius U * discCayleyMobius C * (discCayleyMobius U)⁻¹ = _
      rw [hC]
      exact hgf
    exact hB ▸ hBm

/-- The real SL coordinate change constructs an actual model of the same
original Riemann surface, retaining the entire specified cover square and
its exact conjugate original group. -/
theorem HyperbolicSurfaceModel.exists_adjusted_halfPlane_model
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (U : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    ∃ N : HyperbolicSurfaceModel R,
      (∀ w : ℍ, N.halfPlaneCover w = M.halfPlaneCover (U⁻¹ • w)) ∧
      N.group = Actions.subgroupConjugate (discCayleyMobius U) M.group := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨N, hN⟩ := exists_hyperbolicSurfaceModel_of_uniformization R
    (LiZhongQC.adjustProjection_isUniformization hp U)
  have hcover (w : ℍ) : N.halfPlaneCover w = M.halfPlaneCover (U⁻¹ • w) := congrFun hN w
  exact ⟨N, hcover, M.group_conjugation_of_halfPlaneCover N U hcover⟩

/-- The genuine whole-disc coordinate of the original half-plane. -/
def originalSLDiscCoordinate : ℍ ≃ₜ extendedUnitDisc :=
  cayleyHomeomorph.trans discFiniteHomeomorph.symm

private theorem originalSLDiscCoordinate_coe (w : ℍ) :
    (originalSLDiscCoordinate w).val = cayleyMobius.val (halfPlaneBoundaryPoint w) := by
  have he := discFiniteHomeomorph_symm_coe (halfPlaneToDisc w)
  change _ = cayleyMobius.val (((w : ℂ) : ExtendedComplex))
  rw [cayleyMobius_apply, extendedCayley_halfPlane]
  exact he

/-- The same actual SL action on the entire original disc coordinates. -/
def originalSLDiscHomeomorph (U : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    extendedUnitDisc ≃ₜ extendedUnitDisc :=
  (originalSLDiscCoordinate.symm.trans (Homeomorph.smul U)).trans originalSLDiscCoordinate

theorem originalSLDiscHomeomorph_coordinate
    (U : Matrix.SpecialLinearGroup (Fin 2) ℝ) (w : ℍ) :
    originalSLDiscHomeomorph U (originalSLDiscCoordinate w) = originalSLDiscCoordinate (U • w) := by
  simp only [originalSLDiscHomeomorph, Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
    Homeomorph.smul_apply]

theorem originalSLDiscHomeomorph_coe
    (U : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : extendedUnitDisc) :
    (originalSLDiscHomeomorph U z).val = (discCayleyMobius U).val z.val := by
  obtain ⟨w, rfl⟩ := originalSLDiscCoordinate.surjective z
  rw [originalSLDiscHomeomorph_coordinate, originalSLDiscCoordinate_coe, originalSLDiscCoordinate_coe]
  have hU : halfPlaneBoundaryPoint (U • w) = (realSLMobius U).val (halfPlaneBoundaryPoint w) :=
    (realSLMobius_action U w).symm
  rw [hU]
  change cayleyMobius • (realSLMobius U • halfPlaneBoundaryPoint w) =
    (cayleyMobius * realSLMobius U * cayleyMobius⁻¹) • (cayleyMobius • halfPlaneBoundaryPoint w)
  simp only [mul_smul, inv_smul_smul]

/-- The full disc-cover square follows from the genuine half-plane square;
its domain is the entire original disc, not a selected kernel or seed. -/
theorem HyperbolicSurfaceModel.discCover_coordinate_square
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M N : HyperbolicSurfaceModel R) (U : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hcover : ∀ w : ℍ, N.halfPlaneCover w = M.halfPlaneCover (U⁻¹ • w))
    (z : extendedUnitDisc) :
    N.discCover (originalSLDiscHomeomorph U z) = M.discCover z := by
  obtain ⟨w, rfl⟩ := originalSLDiscCoordinate.surjective z
  rw [originalSLDiscHomeomorph_coordinate]
  change N.halfPlaneCover (U • w) = M.halfPlaneCover w
  rw [hcover, inv_smul_smul]

end LowDimensionalTopology.Geometry.Surfaces
