/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsBoundaryPeriods
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCuffPrimitiveProjection

/-!
# Actual simple full-period projection of every finite-cut intrinsic cuff

An intrinsic cuff is primitive in the exact lift stabilizer. The full simple
ambient period of its same frontier line also preserves that stabilizer's
chosen component. The proved primitive-boundary transfer therefore makes the
intrinsic full period primitive in the whole original group. Its original
projection is a single traversal of a cuff in the prescribed original family,
with equal full BV length. No pants type or three-boundary premise is used.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic Mobius Fuchsian DiscreteGroups
open LowDimensionalTopology.Unproved.Teichmuller

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
  (hdis : L.Pairwise Disjoint)
  (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
    Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
  (P : Set X) (hP : P ∈ geodesicComplementComponents L) (z : M.discCover ⁻¹' P)

include hL hdis hgeo hP

/-- Every actual simple intrinsic cuff of a finite original cut has a
simple full-period original projection in the given cut family. Its original
BV length and literal covering period are preserved. -/
theorem OriginalClosedGeodesic.exists_simple_original_cut_boundary_projection
    (q : OriginalClosedGeodesic (pantsNielsenExtensionModel M P z))
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P z))
    (hqfront : range q.curve ⊆ frontier (pantsNielsenKernel M P z)) :
    ∃ r : OriginalClosedGeodesic M,
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) ∧
      range r.curve = pantsNielsenExtensionProjection M P z '' range q.curve ∧
      r.length = q.length ∧ range r.curve ∈ L ∧
      ∃ (A : Matrix.SpecialLinearGroup (Fin 2) ℝ),
        LiZhongQC.Covers (pantsNielsenExtensionModel M P z).halfPlaneCover A q.toLoop ∧
        LiZhongQC.Covers M.halfPlaneCover A r.toLoop ∧
        IsPrimitive M.group (discCayleyMobius A) := by
  classical
  let N := pantsNielsenExtensionModel M P z
  let K := pantsNielsenKernel M P z
  let E := originalSLDiscCoordinate
  let C := connectedComponentIn (M.halfPlaneCover ⁻¹' P) (E.symm z.val)
  let := (pantsNielsenExtensionRiemannSurface M P z).toRiemannAtlas.toChartedSpace
  obtain ⟨ΓN, hΓN, hpN⟩ := N.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓN, hcovA, hA, htA⟩ := q.exists_actual_hyperbolic_cover hpN
  have hdeckA := (hΓN A).mp hAΓN
  let l := hHyperbolicAxis A hA htA
  have hqAxis : range q.curve = N.halfPlaneCover '' l.carrier :=
    q.trace_eq_axis_image_of_covers hpN A hAΓN hA htA hcovA
  have hpre : N.halfPlaneCover ⁻¹' K = C := pantsNielsenExtensionModel_halfPlane_preimage_kernel M P z
  have hfrontpre : N.halfPlaneCover ⁻¹' frontier K = frontier C := by
    rw [N.halfPlaneCover_covering.isOpenMap.preimage_frontier_eq_frontier_preimage
      N.halfPlaneCover_covering.continuous K, hpre]
  have hlC : l.carrier ⊆ frontier C := by
    intro w hw
    apply (Set.ext_iff.mp hfrontpre w).mp
    exact hqfront (hqAxis.symm ▸ ⟨w, hw, rfl⟩)
  have hgeo' : ∀ T ∈ L, ∃ r : OriginalClosedGeodesic M, range r.curve = T := by
    intro T hT
    obtain ⟨r, _hr, htrace⟩ := hgeo T hT
    exact ⟨r, htrace⟩
  have hPo := (M.geodesicComplement_open_pathConnected L hL hgeo' P hP).1
  have hlF : M.halfPlaneCover '' l.carrier ⊆ frontier P := by
    rintro _ ⟨w, hw, rfl⟩
    have hwF := frontier_connectedComponentIn_open_subset
      (hPo.preimage M.halfPlaneCover_covering.continuous) (E.symm z.val) (hlC hw)
    rw [← M.halfPlaneCover_covering.isOpenMap.preimage_frontier_eq_frontier_preimage
      M.halfPlaneCover_covering.continuous P] at hwF
    exact hwF
  let seed : M.halfPlaneCover ⁻¹' P := ⟨E.symm z.val, by
    change M.discCover (E (E.symm z.val)) ∈ P
    rw [E.apply_symm_apply]
    exact z.property⟩
  have hmeet : (closure (connectedComponentIn (M.halfPlaneCover ⁻¹' P) seed.val) ∩ l.carrier).Nonempty := by
    obtain ⟨u, _v, hu, _hv, _hne⟩ := l.exists_two_points
    exact ⟨u, frontier_subset_closure (hlC hu), hu⟩
  obtain ⟨r₀, B, hB, htB, hr₀, hdeckB, hcovB, hBl, hr₀trace, hBC, hr₀L⟩ :=
    M.geodesicComplement_boundary_line_simple_period L hL hdis hgeo P hP seed l hlF hmeet
  have hBK : discCayleyMobius B ∈ N.group :=
    cayley_deck_mem_pantsStabilizer_of_component_image M P z B hdeckB hBC
  have hAK : discCayleyMobius A ∈ N.group := N.cayley_conjugate_mem_group_of_deck A hdeckA
  have hAM : discCayleyMobius A ∈ M.group := hAK.1
  have hprimAK := q.discPeriod_isPrimitive_of_covers N hq A hdeckA hA htA hcovA
  have hprimBM := r₀.discPeriod_isPrimitive_of_covers M hr₀ B hdeckB hB htB hcovB
  have hfixed : MobiusSameFixedPoints (realSLMobius A) (realSLMobius B) := by
    intro p
    change p ∈ Function.fixedPoints (realSLMobius A).val ↔ p ∈ Function.fixedPoints (realSLMobius B).val
    rw [← hHyperbolicAxis_idealEndpoints A hA htA, ← hHyperbolicAxis_idealEndpoints B hB htB, hBl]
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
  have hsB := r₀.isSimple_of_covers_of_circle_injective hpM hr₀ B ((hΓM B).mpr hdeckB) hB htB hcovB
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
  have hprojImage : pantsNielsenExtensionProjection M P z '' range q.curve = M.halfPlaneCover '' l.carrier := by
    rw [hqAxis, ← image_comp]
    congr 1
  have hlen : r.length = q.length :=
    (r.length_eq_translationLength_of_covers hpM A hAΓM htA hrcov).trans
      (q.length_eq_translationLength_of_covers hpN A hAΓN htA hcovA).symm
  have hrL : range r.curve ∈ L := by
    rw [hrAxis, ← hr₀trace]
    exact hr₀L
  exact ⟨r, hr, hrAxis.trans hprojImage.symm, hlen, hrL, A, hcovA, hrcov, hprimAM⟩

/-- Every actual compact finite cut has a complete disjoint intrinsic cuff
census and a simultaneous simple original projection of each full period.
The projection lands in the prescribed original cut, and keeps the original
BV length of every intrinsic copy. Distinct copies may share the same cuff. -/
theorem HyperbolicSurfaceModel.geodesicComplement_kernel_cuff_projection_census
    (hcompact : IsCompact (closure P))
    (W : HubbardCutCompletion M P z) :
    ∃ (n : ℕ) (q : Fin n → OriginalClosedGeodesic (pantsNielsenExtensionModel M P z))
      (r : Fin n → OriginalClosedGeodesic M),
      (∀ i, Function.Injective
        ((q i).periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P z)) ∧
      Function.Injective (fun i => range (q i).curve) ∧
      Pairwise (fun i j => Disjoint (range (q i).curve) (range (q j).curve)) ∧
      (⋃ i, range (q i).curve) = frontier (pantsNielsenKernel M P z) ∧
      ∀ i, Function.Injective ((r i).periodic.lift : AddCircle (1 : ℝ) → X) ∧
        range (r i).curve = pantsNielsenExtensionProjection M P z '' range (q i).curve ∧
        (r i).length = (q i).length ∧ range (r i).curve ∈ L := by
  classical
  obtain ⟨n, q, hsimple, hinj, hpair, hfront⟩ := M.geodesicComplement_kernel_simple_geodesic_census
    L hL hdis hgeo P hP z hcompact W
  have hchoose (i : Fin n) := (q i).exists_simple_original_cut_boundary_projection
    M L hL hdis hgeo P hP z (hsimple i)
      (fun _ hx => hfront ▸ mem_iUnion.mpr ⟨i, hx⟩)
  choose r hr htrace hlen hmem _hperiod using hchoose
  exact ⟨n, q, r, hsimple, hinj, hpair, hfront, fun i => ⟨hr i, htrace i, hlen i, hmem i⟩⟩

end LowDimensionalTopology.Geometry.Surfaces
