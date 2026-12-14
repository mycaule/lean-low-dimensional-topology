/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryLinePeriod
public import LowDimensionalTopology.Geometry.Fuchsian.CyclicClass.PrimitiveBoundaryTransfer
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCuffProjectionLength
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsSignedPeripheralMatrices
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSLCoordinateModel
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups

/-- The whole intrinsic kernel preimage is the original selected native
component; boundary lifts are its actual frontier. -/
theorem pantsNielsenExtensionModel_halfPlane_preimage_kernel
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P) :
    (pantsNielsenExtensionModel M P z).halfPlaneCover ⁻¹' pantsNielsenKernel M P z =
      connectedComponentIn (M.halfPlaneCover ⁻¹' P) (discToHalfPlane (discFiniteHomeomorph z.val)) := by
  let E := originalSLDiscCoordinate
  have he : E '' connectedComponentIn (M.halfPlaneCover ⁻¹' P) (E.symm z.val) =
      connectedComponentIn (M.discCover ⁻¹' P) z.val := pantsHalfPlane_component_cayley_image M P z
  ext w
  change E w ∈ (pantsNielsenExtensionModel M P z).discCover ⁻¹' pantsNielsenKernel M P z ↔ _
  rw [pantsNielsenExtensionModel_preimage_kernel, ← he]
  constructor
  · rintro ⟨v, hv, hvw⟩
    exact E.injective hvw ▸ hv
  · intro hw
    exact ⟨w, hw, rfl⟩

/-- Every actual simple intrinsic cuff projects to an actual simple full
ambient boundary period with the same whole image and full BV length.
Primitivity in the entire original group is proved using the real adjacent
boundary component, so an unnoticed multicover cannot change the length. -/
theorem OriginalClosedGeodesic.exists_simple_original_pants_boundary_projection
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P)
    (hP : IsHyperbolicPairOfPants M P)
    (q : OriginalClosedGeodesic (pantsNielsenExtensionModel M P z))
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P z))
    (hqfront : range q.curve ⊆ frontier (pantsNielsenKernel M P z)) :
    ∃ r : OriginalClosedGeodesic M,
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) ∧
      range r.curve = pantsNielsenExtensionProjection M P z '' range q.curve ∧ r.length = q.length ∧
      ∃ (A : Matrix.SpecialLinearGroup (Fin 2) ℝ),
        LiZhongQC.Covers (pantsNielsenExtensionModel M P z).halfPlaneCover A q.toLoop ∧
        LiZhongQC.Covers M.halfPlaneCover A r.toLoop ∧ IsPrimitive M.group (discCayleyMobius A) := by
  classical
  let N := pantsNielsenExtensionModel M P z
  let K := pantsNielsenKernel M P z
  let E := originalSLDiscCoordinate
  let C := connectedComponentIn (M.halfPlaneCover ⁻¹' P) (E.symm z.val)
  let := (pantsNielsenExtensionRiemannSurface M P z).toRiemannAtlas.toChartedSpace
  obtain ⟨ΓN, hΓN, hpN⟩ := N.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓN, hcovA, hA, htA⟩ := q.exists_actual_hyperbolic_cover hpN
  have hdeckA := (hΓN A).mp hAΓN
  let L := hHyperbolicAxis A hA htA
  have hqAxis : range q.curve = N.halfPlaneCover '' L.carrier :=
    q.trace_eq_axis_image_of_covers hpN A hAΓN hA htA hcovA
  have hpre : N.halfPlaneCover ⁻¹' K = C := pantsNielsenExtensionModel_halfPlane_preimage_kernel M P z
  have hfrontpre : N.halfPlaneCover ⁻¹' frontier K = frontier C := by
    rw [N.halfPlaneCover_covering.isOpenMap.preimage_frontier_eq_frontier_preimage
      N.halfPlaneCover_covering.continuous K, hpre]
  have hLC : L.carrier ⊆ frontier C := by
    intro w hw
    apply (Set.ext_iff.mp hfrontpre w).mp
    exact hqfront (hqAxis.symm ▸ ⟨w, hw, rfl⟩)
  have hLF : M.halfPlaneCover '' L.carrier ⊆ frontier P := by
    rintro _ ⟨w, hw, rfl⟩
    have hwF := frontier_connectedComponentIn_open_subset
      (hP.1.preimage M.halfPlaneCover_covering.continuous) (E.symm z.val) (hLC hw)
    rw [← M.halfPlaneCover_covering.isOpenMap.preimage_frontier_eq_frontier_preimage
      M.halfPlaneCover_covering.continuous P] at hwF
    exact hwF
  let seed : M.halfPlaneCover ⁻¹' P := ⟨E.symm z.val, by
    change M.discCover (E (E.symm z.val)) ∈ P
    rw [E.apply_symm_apply]
    exact z.property⟩
  have hmeet : (closure (connectedComponentIn (M.halfPlaneCover ⁻¹' P) seed.val) ∩ L.carrier).Nonempty := by
    obtain ⟨u, _v, hu, _hv, _hne⟩ := L.exists_two_points
    exact ⟨u, frontier_subset_closure (hLC hu), hu⟩
  obtain ⟨s, B, hB, htB, hs, hdeckB, hcovB, hBL, _hsTrace, hBC⟩ :=
    hP.exists_simple_period_of_boundary_line seed L hLF hmeet
  have hBK : discCayleyMobius B ∈ N.group :=
    cayley_deck_mem_pantsStabilizer_of_component_image M P z B hdeckB hBC
  have hAK : discCayleyMobius A ∈ N.group := N.cayley_conjugate_mem_group_of_deck A hdeckA
  have hAM : discCayleyMobius A ∈ M.group := hAK.1
  have hprimAK := q.discPeriod_isPrimitive_of_covers N hq A hdeckA hA htA hcovA
  have hprimBM := s.discPeriod_isPrimitive_of_covers M hs B hdeckB hB htB hcovB
  have hfixed : MobiusSameFixedPoints (realSLMobius A) (realSLMobius B) := by
    intro p
    change p ∈ Function.fixedPoints (realSLMobius A).val ↔
      p ∈ Function.fixedPoints (realSLMobius B).val
    rw [← hHyperbolicAxis_idealEndpoints A hA htA, ← hHyperbolicAxis_idealEndpoints B hB htB, hBL]
  have hfixedDisc : MobiusSameFixedPoints (discCayleyMobius A) (discCayleyMobius B) :=
    (mobiusSameFixedPoints_conjugation (realSLMobius A) (realSLMobius B) cayleyMobius).mpr hfixed
  have hhyperA : MobiusHyperbolic (discCayleyMobius A) :=
    (mobiusHyperbolic_isConj (isConj_iff.mpr ⟨cayleyMobius, rfl⟩)).mp
      ((realSLMobius_hyperbolic_iff A hA).mpr htA)
  have hprimAM : IsPrimitive M.group (discCayleyMobius A) :=
    hprimAK.enlarge_of_primitive_same_fixedPoints (fun _ hf => hf.1) hprimBM hBK hfixedDisc hhyperA
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  obtain ⟨ΓM, hΓM, hpM⟩ := M.exists_halfPlaneCover_uniformization
  have hsB := s.isSimple_of_covers_of_circle_injective hpM hs B ((hΓM B).mpr hdeckB) hB htB hcovB
  have hsBM : IsSimple M.group (discCayleyMobius B) := by
    have hh := (isSimple_conjugation (ΓM.map realSLMobius) (realSLMobius B) cayleyMobius).mpr hsB
    rw [M.cayley_conjugate_uniformization_group ΓM hΓM] at hh
    exact hh
  have hsAM : IsSimple M.group (discCayleyMobius A) :=
    hsBM.of_same_fixedPoints hAM hhyperA (fun p => (hfixedDisc p).symm)
  have hsA : IsSimple (ΓM.map realSLMobius) (realSLMobius A) := by
    apply (isSimple_conjugation (ΓM.map realSLMobius) (realSLMobius A) cayleyMobius).mp
    rwa [M.cayley_conjugate_uniformization_group ΓM hΓM]
  have hpA : IsPrimitive (ΓM.map realSLMobius) (realSLMobius A) := by
    apply (isPrimitive_conjugation_iff (ΓM.map realSLMobius) (realSLMobius A) cayleyMobius).mp
    rwa [M.cayley_conjugate_uniformization_group ΓM hΓM]
  have hdeckAM := (M.cayley_conjugate_mem_group_iff_deck A).mp hAM
  have hAΓM := (hΓM A).mpr hdeckAM
  obtain ⟨r, hrcov, hr⟩ := M.exists_original_simple_closed_geodesic_of_simple_primitive_deck
    hpM A hAΓM hA htA hsA hpA
  have hrAxis := r.trace_eq_axis_image_of_covers hpM A hAΓM hA htA hrcov
  have hprojImage : pantsNielsenExtensionProjection M P z '' range q.curve = M.halfPlaneCover '' L.carrier := by
    rw [hqAxis, ← image_comp]
    congr 1
  have hlen : r.length = q.length :=
    (r.length_eq_translationLength_of_covers hpM A hAΓM htA hrcov).trans
      (q.length_eq_translationLength_of_covers hpN A hAΓN htA hcovA).symm
  exact ⟨r, hr, hrAxis.trans hprojImage.symm, hlen, A, hcovA, hrcov, hprimAM⟩

end LowDimensionalTopology.Geometry.Surfaces
