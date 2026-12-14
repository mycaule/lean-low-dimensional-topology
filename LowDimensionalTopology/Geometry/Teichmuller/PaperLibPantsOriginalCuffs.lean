/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibPantsQuotientComparison
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ProjectedGeodesicIntrinsicMinimum
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsWholeModelEquivalence
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNoncompactGeodesicCircle

/-! The three real source peripheral clocks produce actual original
closed geodesics on the same canonical exact-stabilizer quotient. Their
single traversal, disjointness and full frontier census are all proved
without assuming topological pants type or a free basis.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius Fuchsian DiscreteGroups
open TauCeti.UpperHalfPlane TauCeti.UpperHalfPlane.PantsDecomposition

variable {g : ℕ} (hg : 2 ≤ g)
local notation "P" => standardPantsDecomposition hg

theorem paperLibPantsQuotientModel_native_deck (p : Fin (2 * g - 3 + 1))
    (γ : (P).pantsSubgroup p) (z : ℍ) :
    (paperLibPantsQuotientModel hg p).halfPlaneCover ((γ.val : PSL(2, ℝ)) • z) =
      (paperLibPantsQuotientModel hg p).halfPlaneCover z := by
  rw [← paperLibPantsQuotientHomeomorph_square hg p,
    ← paperLibPantsQuotientHomeomorph_square hg p, (P).pantsOrbitProj_smul p γ z]

/-- The actual full source peripheral clock, in the unchanged original
all-rectifiable local geodesic definition and canonical quotient atlas. -/
def paperLibPantsOriginalCuff (p : Fin (2 * g - 3 + 1)) (s : Fin 3) :
    OriginalClosedGeodesic (paperLibPantsQuotientModel hg p) where
  curve t := (paperLibPantsQuotientModel hg p).halfPlaneCover
    (geodesicLine ((P).axis p s) (t * translationLength ((P).isHyperbolic p s)))
  locallyMinimizing := by
    simpa only [zero_add, mul_comm] using
      (paperLibPantsQuotientModel hg p).original_locallyMinimizingArc_projected_affine_geodesic
        (paperLibNativeGeodesicLine_isHGeodesicParam ((P).axis p s))
        0 (translationLength ((P).isHyperbolic p s))
        (translationLength_pos ((P).isHyperbolic p s))
  periodic := by
    intro t
    dsimp only
    rw [add_mul, one_mul, ← (P).gen_smul_geodesicLine_axis p s]
    exact paperLibPantsQuotientModel_native_deck hg p
      ⟨(P).gen p s, (P).gen_mem_pantsSubgroup p s⟩ _

theorem paperLibPantsOriginalCuff_curve (p : Fin (2 * g - 3 + 1)) (s : Fin 3) (t : ℝ) :
    (paperLibPantsOriginalCuff hg p s).curve t =
      paperLibPantsQuotientHomeomorph hg p
        ((P).pantsOrbitCuffCircle p s (Circle.exp (2 * Real.pi * t))) := by
  rw [(P).pantsOrbitCuffCircle_apply_exp, paperLibPantsQuotientHomeomorph_square]
  rfl

/-- Its full original period circle is the real source circle through
the same whole quotient homeomorphism. -/
theorem paperLibPantsOriginalCuff_periodic_lift (p : Fin (2 * g - 3 + 1)) (s : Fin 3)
    (a : AddCircle (1 : ℝ)) :
    (paperLibPantsOriginalCuff hg p s).periodic.lift a =
      paperLibPantsQuotientHomeomorph hg p ((P).pantsOrbitCuffCircle p s
        (AddCircle.homeomorphCircle one_ne_zero a)) := by
  refine Quotient.inductionOn a ?_
  intro t
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  simp only [div_one]
  exact paperLibPantsOriginalCuff_curve hg p s t

theorem paperLibPantsOriginalCuff_simple (p : Fin (2 * g - 3 + 1)) (s : Fin 3) :
    Function.Injective ((paperLibPantsOriginalCuff hg p s).periodic.lift :
      AddCircle (1 : ℝ) → MobiusDomainQuotient (paperLibPantsDiscData hg p).domain) := by
  intro a b hab
  apply (AddCircle.homeomorphCircle one_ne_zero).injective
  apply (P).pantsOrbitCuffCircle_injective p s
  apply (paperLibPantsQuotientHomeomorph hg p).injective
  rw [← paperLibPantsOriginalCuff_periodic_lift, ← paperLibPantsOriginalCuff_periodic_lift]
  exact hab

/-- The trace is the projected whole actual native peripheral axis. -/
theorem paperLibPantsOriginalCuff_trace (p : Fin (2 * g - 3 + 1)) (s : Fin 3) :
    range (paperLibPantsOriginalCuff hg p s).curve =
      (paperLibPantsQuotientModel hg p).halfPlaneCover '' range (geodesicLine ((P).axis p s)) := by
  apply subset_antisymm
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, mem_range_self _, rfl⟩
  · rintro _ ⟨z, ⟨t, rfl⟩, rfl⟩
    refine ⟨t / translationLength ((P).isHyperbolic p s), ?_⟩
    change (paperLibPantsQuotientModel hg p).halfPlaneCover
      (geodesicLine _ ((t / _) * _)) = _
    rw [div_mul_cancel₀ _ (translationLength_pos ((P).isHyperbolic p s)).ne']

theorem paperLibPantsOriginalCuff_trace_image (p : Fin (2 * g - 3 + 1)) (s : Fin 3) :
    range (paperLibPantsOriginalCuff hg p s).curve =
      paperLibPantsQuotientHomeomorph hg p '' range ((P).pantsOrbitCuffCircle p s) := by
  rw [paperLibPantsOriginalCuff_trace, (P).pantsOrbitCuffCircle_range, image_image]
  rfl

theorem paperLibPantsOriginalCuff_distinct (p : Fin (2 * g - 3 + 1)) :
    Function.Injective (fun s : Fin 3 => range (paperLibPantsOriginalCuff hg p s).curve) := by
  intro s t hst
  apply (P).pantsOrbitCuffCircle_ranges_injective p
  apply (paperLibPantsQuotientHomeomorph hg p).injective.image_injective
  simpa only [paperLibPantsOriginalCuff_trace_image] using hst

theorem paperLibPantsOriginalCuff_disjoint (p : Fin (2 * g - 3 + 1)) :
    Pairwise fun s t : Fin 3 => Disjoint (range (paperLibPantsOriginalCuff hg p s).curve)
      (range (paperLibPantsOriginalCuff hg p t).curve) := by
  intro s t hst
  rw [paperLibPantsOriginalCuff_trace_image, paperLibPantsOriginalCuff_trace_image]
  exact Set.disjoint_image_of_injective (paperLibPantsQuotientHomeomorph hg p).injective
    ((P).pantsOrbitCuffCircle_pairwise_disjoint p hst)

/-- These three real original geodesics exhaust the actual retained frontier. -/
theorem paperLibPantsOriginalCuff_frontier_union (p : Fin (2 * g - 3 + 1)) :
    (⋃ s : Fin 3, range (paperLibPantsOriginalCuff hg p s).curve) =
      frontier (paperLibPantsOriginalKernel hg p) := by
  simp_rw [paperLibPantsOriginalCuff_trace_image]
  rw [← image_iUnion, (P).pantsOrbitCuffCircle_iUnion_range,
    (paperLibPantsQuotientHomeomorph hg p).image_frontier,
    paperLibPantsQuotientHomeomorph_kernel_image]

/-- ALL intrinsic frontier components are the three actual original
geodesic traces, with the original full periods retained. -/
theorem paperLibPantsOriginalCuff_frontier_census (p : Fin (2 * g - 3 + 1)) :
    range (fun s : Fin 3 => range (paperLibPantsOriginalCuff hg p s).curve) =
      {C | ∃ x ∈ frontier (paperLibPantsOriginalKernel hg p),
        connectedComponentIn (frontier (paperLibPantsOriginalKernel hg p)) x = C} := by
  calc
    _ = (fun C => paperLibPantsQuotientHomeomorph hg p '' C) ''
        range (fun s : Fin 3 => range ((P).pantsOrbitCuffCircle p s)) := by
      rw [← range_comp]
      exact congrArg range (funext (paperLibPantsOriginalCuff_trace_image hg p))
    _ = _ := by
      rw [(P).pantsOrbitCuffCircle_frontier_census,
        frontier_component_census_image, paperLibPantsQuotientHomeomorph_kernel_image]

theorem paperLibPantsOriginalKernel_frontier_preimage (p : Fin (2 * g - 3 + 1)) :
    (paperLibPantsQuotientModel hg p).halfPlaneCover ⁻¹'
        frontier (paperLibPantsOriginalKernel hg p) = frontier ((P).pantsCover p) := by
  rw [(paperLibPantsQuotientModel hg p).halfPlaneCover_covering.isOpenMap.preimage_frontier_eq_frontier_preimage
    (paperLibPantsQuotientModel hg p).halfPlaneCover_covering.continuous,
    paperLibPantsOriginalKernel_preimage, (P).frontier_interior_pantsCover]

end LowDimensionalTopology.Geometry.Teichmuller
