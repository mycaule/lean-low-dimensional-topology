/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCompletedCutFibres
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicCuffComparison

/-! Whole intrinsic comparisons preserving the kernels give an actual
homeomorphism of the completed disjoint unions. Matching the two induced
global cuff maps makes its actual projected values constant on each
original gluing fiber. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {S : ClosedRiemannSurface Y}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {N : HyperbolicSurfaceModel S.toRiemannSurface}
    {g : ℕ} {inc : OriginalFNCuffIncidence g}

/-- Restrict the given whole comparison to the same closed kernels. -/
def OriginalFNIntrinsicPants.closedKernelComparison
    {C : Set X} {U : Set Y}
    {globalM : Fin 3 → OriginalClosedGeodesic M}
    {globalN : Fin 3 → OriginalClosedGeodesic N}
    (D : OriginalFNIntrinsicPants M C globalM) (E : OriginalFNIntrinsicPants N U globalN)
    (F : D.Extension ≃ₜ E.Extension) (hK : F '' D.kernel = E.kernel) :
    closure D.kernel ≃ₜ closure E.kernel :=
  (F.image (closure D.kernel)).trans (Homeomorph.setCongr (by rw [F.image_closure, hK]))

/-- Compare every original completed piece without identifying any
distinct boundary copies in the disjoint union. -/
def OriginalFNRealization.completedCutComparison
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hK : ∀ a, F a '' (D.pants a).kernel = (E.pants a).kernel) :
    D.CompletedCut ≃ₜ E.CompletedCut where
  toEquiv := Equiv.sigmaCongrRight fun a =>
    ((D.pants a).closedKernelComparison (E.pants a) (F a) (hK a)).toEquiv
  continuous_toFun := continuous_sigma fun a => continuous_sigmaMk.comp
    ((D.pants a).closedKernelComparison (E.pants a) (F a) (hK a)).continuous
  continuous_invFun := continuous_sigma fun a => continuous_sigmaMk.comp
    ((D.pants a).closedKernelComparison (E.pants a) (F a) (hK a)).symm.continuous

/-- The actual target projection of the specified whole comparison on
each original completed source piece. -/
def OriginalFNRealization.completedComparisonProjection
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension) : C(D.CompletedCut, Y) where
  toFun x := (E.pants x.1).projection (F x.1 x.2.val)
  continuous_toFun := continuous_sigma fun a => (E.pants a).projection.continuous.comp
    ((F a).continuous.comp continuous_subtype_val)

theorem OriginalFNRealization.completedCutComparison_projection
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hK : ∀ a, F a '' (D.pants a).kernel = (E.pants a).kernel) (x : D.CompletedCut) :
    E.completedCutProjection (D.completedCutComparison E F hK x) =
      D.completedComparisonProjection E F x := rfl

set_option maxHeartbeats 800000 in
/-- Any actual boundary representative over a specified original cuff
point belongs to one of its two literal copies. Its projected comparison
value is that copy's actual trace homeomorphism. -/
theorem OriginalFNRealization.completedComparisonProjection_on_cuff
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hlabel : ∀ a i, F a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve)
    (j : Fin (3 * g - 3)) (z : range (D.cuff j).curve)
    (x : D.CompletedCut) (hx : D.completedCutProjection x = z.val) :
    ∃ b : Fin 2, D.completedComparisonProjection E F x =
      (D.copyCuffTraceComparison E F hlabel (j, b) z).val := by
  have hcut : D.completedCutProjection x ∈ ⋃₀ range (fun k => range (D.cuff k).curve) := by
    refine mem_sUnion.mpr ⟨range (D.cuff j).curve, mem_range_self j, ?_⟩
    rw [hx]
    exact z.property
  have hfront := (D.completedPoint_frontier_iff_on_cut x.1 x.2).mpr hcut
  let y : originalFNCuffIntrinsicFiber D j z := ⟨x.1, ⟨⟨x.2.val, hfront⟩, hx⟩⟩
  obtain ⟨b, hb⟩ := D.copyPointOver_surjective j z y
  have hv := congrArg (fun w : originalFNCuffIntrinsicFiber D j z =>
    (E.pants w.1).projection (F w.1 w.2.val.val)) hb
  refine ⟨b, ?_⟩
  exact hv.symm.trans (D.copyCuffTraceComparison_val E F hlabel (j, b) z).symm

/-- Matching the two actual induced cuff homeomorphisms gives the same
comparison value at every representative of the original cuff point. -/
theorem OriginalFNRealization.completedComparisonProjection_on_matched_cuff
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hlabel : ∀ a i, F a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve)
    (hmatch : ∀ j, D.copyCuffTraceComparison E F hlabel (j, 0) =
      D.copyCuffTraceComparison E F hlabel (j, 1))
    (j : Fin (3 * g - 3)) (z : range (D.cuff j).curve)
    (x : D.CompletedCut) (hx : D.completedCutProjection x = z.val) :
    D.completedComparisonProjection E F x =
      (D.copyCuffTraceComparison E F hlabel (j, 0) z).val := by
  obtain ⟨b, hb⟩ := D.completedComparisonProjection_on_cuff E F hlabel j z x hx
  fin_cases b
  · exact hb
  · exact hb.trans (congrArg (fun T : range (D.cuff j).curve ≃ₜ range (E.cuff j).curve =>
      (T z).val) (hmatch j).symm)

/-- The actual target projected values are constant on every original
completed-cut fiber, including self-glued boundary copies. -/
theorem OriginalFNRealization.completedComparisonProjection_factors
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hlabel : ∀ a i, F a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve)
    (hmatch : ∀ j, D.copyCuffTraceComparison E F hlabel (j, 0) =
      D.copyCuffTraceComparison E F hlabel (j, 1))
    (x y : D.CompletedCut) (hxy : D.completedCutProjection x = D.completedCutProjection y) :
    D.completedComparisonProjection E F x = D.completedComparisonProjection E F y := by
  by_cases hx : D.completedCutProjection x ∈ ⋃₀ range (fun j => range (D.cuff j).curve)
  · obtain ⟨C, ⟨j, rfl⟩, hxj⟩ := mem_sUnion.mp hx
    let z : range (D.cuff j).curve := ⟨D.completedCutProjection x, hxj⟩
    exact (D.completedComparisonProjection_on_matched_cuff E F hlabel hmatch j z x rfl).trans
      (D.completedComparisonProjection_on_matched_cuff E F hlabel hmatch j z y hxy.symm).symm
  · exact congrArg (D.completedComparisonProjection E F)
      (D.completedCutProjection_injective_off_cut x y hx hxy)

/-- Kernel preservation makes the completed comparison preserve precisely
the off-cut points of the two unchanged original surfaces. -/
theorem OriginalFNRealization.completedComparisonProjection_off_cut_iff
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hK : ∀ a, F a '' (D.pants a).kernel = (E.pants a).kernel) (x : D.CompletedCut) :
    D.completedComparisonProjection E F x ∉ ⋃₀ range (fun j => range (E.cuff j).curve) ↔
      D.completedCutProjection x ∉ ⋃₀ range (fun j => range (D.cuff j).curve) := by
  let y := D.completedCutComparison E F hK x
  have hE := E.completedPoint_kernel_iff_off_cut y.1 y.2
  have hKiff : F x.1 x.2.val ∈ (E.pants x.1).kernel ↔ x.2.val ∈ (D.pants x.1).kernel := by
    rw [← hK x.1]
    exact (F x.1).injective.mem_set_image
  exact hE.symm.trans (hKiff.trans (D.completedPoint_kernel_iff_off_cut x.1 x.2))

end LowDimensionalTopology.Geometry.Teichmuller
