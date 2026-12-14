/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNShortestSeams
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalShortestSeamLiftEndpoints
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleCuffLiftAxis

/-! The actual endpoints of every given original shortest seam, in every
given continuous lift, are genuine common-perpendicular feet on the complete
lifted cuffs. All complete axes and endpoint orthogonality are conclusions
of the original all-rectifiable minimum.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}

/-- For a specified original shortest C1 seam and any actual continuous
lift, produce its two complete lifted cuffs and genuine perpendicular feet.
The original seam and its prescribed two cuff labels are retained. -/
theorem OriginalFNIntrinsicPants.shortest_c1_seam_lift_common_perpendicular
    (D : OriginalFNIntrinsicPants M C global) (i j : Fin 3) (hij : i ≠ j)
    (p : HyperbolicSurfaceC1CurvePiece D.model)
    (hp0 : p.curve 0 ∈ range (D.cuff i).curve)
    (hp1 : p.curve 1 ∈ range (D.cuff j).curve)
    (hmin : ∀ q : RiemannSurfaceRectifiableCurvePiece D.riemannSurface,
      range q.curve ⊆ closure D.kernel → q.curve 0 ∈ range (D.cuff i).curve →
      q.curve 1 ∈ range (D.cuff j).curve →
        ENNReal.ofReal p.length ≤ D.model.rectifiableCurveLength q)
    (f : C(I, ℍ)) (hf : ∀ t : I, D.model.halfPlaneCover (f t) = p.curve t) :
    ∃ L K N : HalfPlaneLine,
      range (D.cuff i).curve = D.model.halfPlaneCover '' L.carrier ∧
      range (D.cuff j).curve = D.model.halfPlaneCover '' K.carrier ∧
      f 0 ≠ f 1 ∧ L.OrthogonalAt N (f 0) ∧ K.OrthogonalAt N (f 1) := by
  have h0 : D.model.halfPlaneCover (f 0) ∈ range (D.cuff i).curve := (hf 0).symm ▸ hp0
  have h1 : D.model.halfPlaneCover (f 1) ∈ range (D.cuff j).curve := (hf 1).symm ▸ hp1
  obtain ⟨L, h0L, hL⟩ := (D.cuff i).exists_complete_line_through_lift (f 0) h0
  obtain ⟨K, h1K, hK⟩ := (D.cuff j).exists_complete_line_through_lift (f 1) h1
  have hne : f 0 ≠ f 1 := by
    intro he
    have hh : D.model.halfPlaneCover (f 0) ∈ range (D.cuff j).curve := he.symm ▸ h1
    exact hij (D.cuff_index_eq_of_common_point h0 hh)
  have hfront (k : Fin 3) : range (D.cuff k).curve ⊆ frontier D.kernel := by
    intro x hx
    rw [D.frontier_eq_iUnion_cuff]
    exact mem_iUnion.mpr ⟨k, hx⟩
  have hLS : L.carrier ⊆ D.model.halfPlaneCover ⁻¹' closure D.kernel := by
    intro z hz
    exact frontier_subset_closure (hfront i (hL.symm ▸ ⟨z, hz, rfl⟩))
  have hKS : K.carrier ⊆ D.model.halfPlaneCover ⁻¹' closure D.kernel := by
    intro z hz
    exact frontier_subset_closure (hfront j (hK.symm ▸ ⟨z, hz, rfl⟩))
  have hmin' (q : RiemannSurfaceRectifiableCurvePiece D.riemannSurface)
      (hq : range q.curve ⊆ closure D.kernel)
      (hq0 : q.curve 0 ∈ range (D.cuff i).curve)
      (hq1 : q.curve 1 ∈ range (D.cuff j).curve) :
      D.model.rectifiableCurveLength p.toRectifiable ≤ D.model.rectifiableCurveLength q := by
    rw [p.toRectifiable_length]
    exact hmin q hq hq0 hq1
  obtain ⟨N, hN0, hN1⟩ := shortest_original_seam_lift_common_perpendicular D.model D.kernel
    (range (D.cuff i).curve) (range (D.cuff j).curve)
    (D.model.halfPlaneCover ⁻¹' closure D.kernel) rfl D.closed_kernel_preimage_hConvex
    p.toRectifiable hmin' f hf L K hLS hKS
    (fun _ hx => hL.symm ▸ hx) (fun _ hx => hK.symm ▸ hx) h0L h1K hne
  exact ⟨L, K, N, hL, hK, hne, hN0, hN1⟩

end LowDimensionalTopology.Geometry.Teichmuller
