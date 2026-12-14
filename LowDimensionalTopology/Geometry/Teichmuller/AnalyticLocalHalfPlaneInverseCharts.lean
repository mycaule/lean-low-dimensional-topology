/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.RiemannianConformality
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticLifting
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.RiemannManifold
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

/-! The actual inverse of an analytic local half-plane sheet is analytic
in every original target chart. The sheet and its inverse are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped Manifold UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

/-- A specified local sheet of a map holomorphic on its actual domain has
an analytic inverse in every original target chart. -/
theorem analytic_halfPlane_sheet_inverse
    {Y : Type*} [TopologicalSpace Y] (R : RiemannSurface Y)
    (q : ℍ → Y) (U : Set ℍ)
    (hq : letI := R.toRiemannAtlas.toChartedSpace
      ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) q z)
    (l : OpenPartialHomeomorph ℍ Y) (hl : q = (l : ℍ → Y))
    (hU : l.source ⊆ U) (e : OriginalComplexChart R) :
    AnalyticOnNhd ℂ (fun w => ((l.symm (e.val.symm w) : ℍ) : ℂ))
      (e.val.symm.trans l.symm).source := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let a := chartAt ℂ (UpperHalfPlane.I : ℍ)
  let P := a.symm.trans (l.trans e.val)
  have hP : AnalyticOnNhd ℂ P P.source := by
    apply DifferentiableOn.analyticOnNhd _ P.open_source
    intro w hw
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) a.symm w :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ (UpperHalfPlane.I : ℍ)) hw.1
    have h2 := hq (a.symm w) (hU hw.2.1)
    have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.val (q (a.symm w)) :=
      mdifferentiableAt_atlas e.property (by
      change q (a.symm w) ∈ e.val.source
      rw [hl]
      exact hw.2.2)
    have hh := h3.comp w (h2.comp w h1)
    apply DifferentiableAt.differentiableWithinAt
    rw [mdifferentiableAt_iff_differentiableAt] at hh
    change DifferentiableAt ℂ (fun x => e.val (l (a.symm x))) w
    simpa only [Function.comp_def, hl] using hh
  have hi := openPartialHomeomorph_analytic_inverse P hP
  intro w hw
  have hwP : w ∈ P.target := by
    change (w ∈ e.val.target ∧ e.val.symm w ∈ l.target) ∧
      l.symm (e.val.symm w) ∈ a.source
    exact ⟨⟨hw.1, hw.2⟩, by trivial⟩
  exact hi w hwP

end LowDimensionalTopology.Geometry.Teichmuller
