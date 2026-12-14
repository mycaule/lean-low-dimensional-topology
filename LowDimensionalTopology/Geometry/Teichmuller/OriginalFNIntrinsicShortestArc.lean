/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AnalyticHomeomorphMetricTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFiniteGeodesicComponents
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCompactShortestArc
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCuffPrimitiveProjection
public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.HorocyclicRegions
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedKernelMap
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsReflectionCopyComponents

/-! The specified intrinsic FN model has an actual convex full closed-kernel
preimage. Its given ordered cuff pair therefore admits a genuine C1 geodesic
arc minimizing against all original rectifiable competitors. Its model,
labels, original atlas and literal BV length stay unchanged. Strict interior
and regular orthogonal endpoint germs are further obligations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval ENNReal
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {cuff : Fin 3 → OriginalClosedGeodesic M}

/-- The entire preimage of the given intrinsic kernel is genuinely convex
for the specified independent model, via its actual SL covering square. -/
theorem OriginalFNIntrinsicPants.closed_kernel_preimage_hConvex
    (D : OriginalFNIntrinsicPants M C cuff) :
    HConvex (D.model.halfPlaneCover ⁻¹' closure D.kernel) := by
  let N := pantsNielsenExtensionModel M C D.seed
  let E : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  let w : M.halfPlaneCover ⁻¹' C := ⟨E.symm D.seed.val, by
    change M.discCover (E (E.symm D.seed.val)) ∈ C
    rw [E.apply_symm_apply]
    exact D.seed.property⟩
  have hN : HConvex (N.halfPlaneCover ⁻¹' D.kernel) := by
    rw [pantsNielsenExtensionModel_halfPlane_preimage_kernel]
    exact D.pants.halfPlane_component_hConvex M C w
  have hNc : HConvex (N.halfPlaneCover ⁻¹' closure D.kernel) := by
    rw [N.halfPlaneCover_covering.isOpenMap.preimage_closure_eq_closure_preimage
      N.halfPlaneCover_covering.continuous]
    exact hN.closure
  obtain ⟨U, hU⟩ := D.model.exists_analyticHomeomorph_realSL N
    (Homeomorph.refl D.Extension) (RiemannAnalyticMap.id D.riemannSurface.toRiemannAtlas)
  have hpre : D.model.halfPlaneCover ⁻¹' closure D.kernel =
      (U • · : ℍ → ℍ) ⁻¹' (N.halfPlaneCover ⁻¹' closure D.kernel) := by
    ext u
    change D.model.halfPlaneCover u ∈ closure D.kernel ↔ N.halfPlaneCover (U • u) ∈ closure D.kernel
    rw [hU]
    rfl
  rw [hpre]
  exact hNc.isometry_preimage (isometry_smul ℍ U)

/-- For the given original intrinsic pants and any ordered distinct cuff
labels, an actual C1 geodesic arc minimizes against all original rectifiable
competitors. The model and the two given cuff labels are unchanged. -/
theorem OriginalFNIntrinsicPants.exists_shortest_c1_arc
    (D : OriginalFNIntrinsicPants M C cuff) (i j : Fin 3) (hij : i ≠ j) :
    ∃ p : HyperbolicSurfaceC1CurvePiece D.model,
      range p.curve ⊆ closure D.kernel ∧ IsOriginalGeodesicArc D.model p.curve ∧
      p.curve 0 ∈ range (D.cuff i).curve ∧ p.curve 1 ∈ range (D.cuff j).curve ∧
      ∀ c : RiemannSurfaceRectifiableCurvePiece D.riemannSurface,
        range c.curve ⊆ closure D.kernel → c.curve 0 ∈ range (D.cuff i).curve →
        c.curve 1 ∈ range (D.cuff j).curve →
          ENNReal.ofReal p.length ≤ D.model.rectifiableCurveLength c := by
  have hfront (k : Fin 3) : range (D.cuff k).curve ⊆ frontier D.kernel := by
    intro x hx
    rw [D.frontier_eq_iUnion_cuff]
    exact mem_iUnion.mpr ⟨k, hx⟩
  have hdis : Disjoint (range (D.cuff i).curve) (range (D.cuff j).curve) := by
    apply disjoint_left.mpr
    intro x hi hj
    exact hij (D.cuff_index_eq_of_common_point hi hj)
  obtain ⟨p, hpA, hpB, hpC, harc, _hdist, hmin⟩ :=
    D.model.exists_shortest_c1_geodesicArc_between_compact_sets (closure D.kernel)
      D.closed_kernel_preimage_hConvex (range (D.cuff i).curve) (range (D.cuff j).curve)
      (D.cuff i).isCompact_trace (D.cuff j).isCompact_trace
      ⟨(D.cuff i).curve 0, mem_range_self 0⟩ ⟨(D.cuff j).curve 0, mem_range_self 0⟩ hdis
      ((hfront i).trans frontier_subset_closure) ((hfront j).trans frontier_subset_closure)
  exact ⟨p, hpC, harc, hpA, hpB, hmin⟩

end LowDimensionalTopology.Geometry.Teichmuller
