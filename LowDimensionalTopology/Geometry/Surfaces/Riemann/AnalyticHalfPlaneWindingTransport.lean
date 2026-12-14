/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ChartwiseRectifiability
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.MonotoneCoordinateWinding

/-! # Positive winding through actual analytic half-plane covering sheets -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Auxiliary.Analysis

/-- Positive winding in an actual half-plane parameter is positive in
every original target chart of an analytic local-homeomorphism projection. -/
theorem positiveLocalWinding_comp_analytic_halfPlane_localHomeomorph
    {X : Type} [TopologicalSpace X] (A : RiemannAtlas X) (p : ℍ → X)
    (hp : RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) A p)
    (hl : IsLocalHomeomorph p) (f : ℂ → ℍ) (hf : Continuous f)
    {U : Set ℂ} (hU : IsOpen U) (hfi : InjOn (fun z : ℂ => (f z : ℂ)) U)
    {z : ℂ} (hz : z ∈ U)
    (hw : HasPositiveLocalWindingAt (fun w : ℂ => (f w : ℂ)) z)
    (χ : OpenPartialHomeomorph X ℂ) (hχ : χ ∈ A.charts) (hzχ : p (f z) ∈ χ.source) :
    HasPositiveLocalWindingAt (fun w : ℂ => χ (p (f w))) z := by
  let a := chartAt ℂ (f z)
  have ha : a ∈ (RiemannAtlas.ofManifold ℍ).charts := chart_mem_atlas ℂ (f z)
  have has (w : ℍ) : w ∈ a.source := by change w ∈ (univ : Set ℍ); trivial
  obtain ⟨l, hzl, hle⟩ := hl (f z)
  let P := a.symm.trans (l.trans χ)
  have hsub : P.source ⊆ riemannChartMapDomain a p χ := by
    intro w hw'
    change w ∈ a.target ∧ a.symm w ∈ l.source ∧ l (a.symm w) ∈ χ.source at hw'
    refine ⟨hw'.1, ?_⟩
    change p (a.symm w) ∈ χ.source
    rw [hle]
    exact hw'.2.2
  have hP : AnalyticOnNhd ℂ P P.source := by
    apply AnalyticOnNhd.congr P.open_source ((hp.2 a ha χ hχ).mono hsub)
    intro w _
    change χ (p (a.symm w)) = χ (l (a.symm w))
    rw [hle]
  have hzP : (f z : ℂ) ∈ P.source := by
    change a (f z) ∈ a.target ∧ a.symm (a (f z)) ∈ l.source ∧
      l (a.symm (a (f z))) ∈ χ.source
    rw [a.left_inv (has (f z)), ← hle]
    exact ⟨a.map_source (has (f z)), hzl, hzχ⟩
  have hval (w : ℍ) : P (w : ℂ) = χ (p w) := by
    change χ (l (a.symm (a w))) = χ (p w)
    rw [a.left_inv (has w), hle]
  have hd : deriv P (f z : ℂ) ≠ 0 :=
    openPartialHomeomorph_analytic_forward_deriv_ne_zero P hP (f z : ℂ) hzP
  have hpost := hw.postcomp_holomorphic hU hz
    (UpperHalfPlane.continuous_coe.comp hf).continuousOn hfi
    P.open_source hzP (fun w hw' => (hP w hw').differentiableAt.differentiableWithinAt) hd
  simpa only [Function.comp_def, hval] using hpost

end LowDimensionalTopology.Geometry.Surfaces
