/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsLabeledPrimitivePeriods
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology ContinuousMap
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups.Action

/-- Every given ordered family of the original three simple cuffs has
coherent actual full-period matrices. The supplied curves and all their BV
lengths are retained, with the actual reversed traversal allowed explicitly. -/
theorem pantsOriginalKernel_given_cuffs_coherent_peripheral_matrices
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P)
    (hP : IsHyperbolicPairOfPants M P)
    (q : Fin 3 → OriginalClosedGeodesic (pantsNielsenExtensionModel M P z))
    (hq : ∀ i, Function.Injective
      ((q i).periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P z))
    (hdistinct : Function.Injective (fun i => range (q i).curve))
    (hcensus : range (fun i => range (q i).curve) =
      {T | ∃ x ∈ frontier (pantsNielsenKernel M P z),
        connectedComponentIn (frontier (pantsNielsenKernel M P z)) x = T}) :
    let N := pantsNielsenExtensionModel M P z
    ∃ b : FreeGroupBasis (Fin 2) N.group,
    ∃ D A : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      discCayleyMobius D = (b 0).val ∧ discCayleyMobius A = (b 1).val ∧
      Subgroup.closure ({discCayleyMobius D, discCayleyMobius A} : Set complexMobiusGroup) = N.group ∧
      ∀ i : Fin 3,
        let C := ![D, A, (A * D)⁻¹] i
        ∃ (hC : realSLMobius C ≠ 1) (htC : 4 < (Matrix.trace C.val) ^ 2),
          (LiZhongQC.Covers N.halfPlaneCover C (q i).toLoop ∨
            LiZhongQC.Covers N.halfPlaneCover C ⟨(q i).toLoop.1, (q i).toLoop.2.symm⟩) ∧
          range (q i).curve = N.halfPlaneCover '' (hHyperbolicAxis C hC htC).carrier ∧
          (q i).length = ENNReal.ofReal (hTranslationLength (hSLIsometry C)) := by
  let N := pantsNielsenExtensionModel M P z
  obtain ⟨b, hperiods⟩ :=
    pantsOriginalKernel_given_cuffs_primitive_peripheral_period_words M P z hP q hq hdistinct hcensus
  obtain ⟨D, hD, _hDdeck⟩ := N.exists_deck_matrix_of_disc_group (b 0)
  obtain ⟨A, hA, _hAdeck⟩ := N.exists_deck_matrix_of_disc_group (b 1)
  have hgen : Subgroup.closure ({discCayleyMobius D, discCayleyMobius A} : Set complexMobiusGroup) = N.group := by
    rw [hD, hA]
    exact free_basis_pair_closure N.group b
  have hword (i : Fin 3) : discCayleyMobius (![D, A, (A * D)⁻¹] i) =
      (pantsBasisPeripheralWord b i).val := by
    fin_cases i
    · exact hD
    · exact hA
    · change originalDiscPeriodHom (A * D)⁻¹ = _
      rw [map_inv, map_mul]
      change (discCayleyMobius A * discCayleyMobius D)⁻¹ = _
      rw [hA, hD]
      rfl
  refine ⟨b, D, A, hD, hA, hgen, ?_⟩
  intro i
  obtain ⟨B, hB, htB, hcovB, _haxisB, f, hf, _hprim, g, hg⟩ := hperiods i
  let C := ![D, A, (A * D)⁻¹] i
  let w : N.group := pantsBasisPeripheralWord b i
  have hCword : discCayleyMobius C = w.val := hword i
  obtain ⟨hhyper, hcov⟩ := original_period_covers_conjugate_word_or_reverse N (q i)
    B C hB htB hcovB f w g hf hCword hg
  have hC : realSLMobius C ≠ 1 := hhyper.1.1
  have htC : 4 < (Matrix.trace C.val) ^ 2 := (realSLMobius_hyperbolic_iff C hC).mp hhyper
  have hCm : cayleyMobius * realSLMobius C * cayleyMobius⁻¹ ∈ N.group := by
    change discCayleyMobius C ∈ N.group
    rw [hCword]
    exact w.property
  have hdeck : ∀ v : ℍ, N.halfPlaneCover (C • v) = N.halfPlaneCover v :=
    (N.cayley_conjugate_mem_group_iff_deck C).mp hCm
  exact ⟨hC, htC, hcov,
    original_axis_image_of_oriented_or_reversed_cover N (q i) C hdeck hC htC hcov,
    original_length_of_oriented_or_reversed_cover N (q i) C hdeck hhyper hcov⟩

end LowDimensionalTopology.Geometry.Surfaces
