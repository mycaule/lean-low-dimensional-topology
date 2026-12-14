/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.Atlas
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.MonotoneCoordinateWinding
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.LocalWindingSign

/-! # Independence of positive local winding from the analytic target chart -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ComplexConjugate

namespace LowDimensionalTopology.Geometry.Surfaces
open Auxiliary.Analysis

/-- Positive local winding is unchanged by replacing the target chart
with another chart of the actual analytic atlas. -/
theorem positiveLocalWinding_change_analytic_chart
    {X : Type} [TopologicalSpace X] (A : RiemannAtlas X)
    (f : ℂ → X) {U : Set ℂ} (hU : IsOpen U) (hfc : ContinuousOn f U)
    (χ ψ : OpenPartialHomeomorph X ℂ) (hχ : χ ∈ A.charts) (hψ : ψ ∈ A.charts)
    (hi : InjOn (χ ∘ f) (U ∩ f ⁻¹' χ.source))
    {p : ℂ} (hp : p ∈ U) (hpχ : f p ∈ χ.source) (hpψ : f p ∈ ψ.source)
    (hw : HasPositiveLocalWindingAt (χ ∘ f) p) :
    HasPositiveLocalWindingAt (ψ ∘ f) p := by
  let D := U ∩ f ⁻¹' χ.source
  let V := U ∩ f ⁻¹' (χ.source ∩ ψ.source)
  let T := χ.symm.trans ψ
  have hD : IsOpen D := hfc.isOpen_inter_preimage hU χ.open_source
  have hV : IsOpen V := hfc.isOpen_inter_preimage hU (χ.open_source.inter ψ.open_source)
  have hpD : p ∈ D := ⟨hp, hpχ⟩
  have hpV : p ∈ V := ⟨hp, hpχ, hpψ⟩
  have hcont : ContinuousOn (χ ∘ f) D :=
    χ.continuousOn.comp (hfc.mono inter_subset_left) (fun _ hz => hz.2)
  have hpT : χ (f p) ∈ T.source := by
    change χ (f p) ∈ χ.target ∧ χ.symm (χ (f p)) ∈ ψ.source
    rw [χ.left_inv hpχ]
    exact ⟨χ.map_source hpχ, hpψ⟩
  have hpost := hw.postcomp_holomorphic hD hpD hcont hi T.open_source hpT
    (fun z hz => (A.compatible χ hχ ψ hψ z hz).differentiableAt.differentiableWithinAt)
    (A.transition_deriv_ne_zero χ ψ hχ hψ _ hpT)
  apply hpost.congr_on hV hpV
  intro z hz
  change ψ (χ.symm (χ (f z))) = ψ (f z)
  rw [χ.left_inv hz.2.1]

/-- The two possible winding signs of an embedding are independent of
the analytic target chart. -/
theorem localWindingSign_change_analytic_chart
    {X : Type} [TopologicalSpace X] (A : RiemannAtlas X)
    (f : ℂ → X) {U : Set ℂ} (hU : IsOpen U) (hfc : ContinuousOn f U)
    (χ ψ : OpenPartialHomeomorph X ℂ) (hχ : χ ∈ A.charts) (hψ : ψ ∈ A.charts)
    (hi : InjOn (χ ∘ f) (U ∩ f ⁻¹' χ.source))
    {p : ℂ} (hp : p ∈ U) (hpχ : f p ∈ χ.source) (hpψ : f p ∈ ψ.source)
    {d : ℤ} (hd : d = 1 ∨ d = -1) (hw : HasLocalWindingAt (χ ∘ f) p d) :
    HasLocalWindingAt (ψ ∘ f) p d := by
  rcases hd with rfl | rfl
  · exact hasLocalWindingAt_one_iff.mpr
      (positiveLocalWinding_change_analytic_chart A f hU hfc χ ψ hχ hψ hi hp hpχ hpψ
        (hasLocalWindingAt_one_iff.mp hw))
  · let V := conj ⁻¹' U
    have hV : IsOpen V := hU.preimage Complex.continuous_conj
    have hfc' : ContinuousOn (f ∘ conj) V :=
      hfc.comp Complex.continuous_conj.continuousOn (fun _ hz => hz)
    have hi' : InjOn (χ ∘ (f ∘ conj)) (V ∩ (f ∘ conj) ⁻¹' χ.source) := by
      intro z hz w hw' heq
      have hconj := hi ⟨hz.1, hz.2⟩ ⟨hw'.1, hw'.2⟩ heq
      simpa only [Complex.conj_conj] using congrArg conj hconj
    have hp' : conj p ∈ V := by simpa only [V, mem_preimage, Complex.conj_conj] using hp
    have hpre : HasPositiveLocalWindingAt (χ ∘ (f ∘ conj)) (conj p) := by
      apply hasLocalWindingAt_one_iff.mp
      simpa only [neg_neg, Function.comp_assoc] using hw.precomp_conj
    have hpost := positiveLocalWinding_change_analytic_chart A (f ∘ conj) hV hfc'
      χ ψ hχ hψ hi' hp' (by simpa using hpχ) (by simpa using hpψ) hpre
    simpa only [Function.comp_def, Complex.conj_conj] using
      (hasLocalWindingAt_one_iff.mpr hpost).precomp_conj

end LowDimensionalTopology.Geometry.Surfaces
