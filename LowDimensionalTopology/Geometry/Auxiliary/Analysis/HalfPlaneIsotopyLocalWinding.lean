/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.OpenIsotopyLocalWinding
public import LowDimensionalTopology.External.TauCeti.Topology.Homotopy.Isotopy.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology

/-! Actual upper-half-plane ambient isotopies preserve positive local
winding in the literal complex coordinate, with no differentiability or
auxiliary global plane coordinate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis
open TauCeti

/-- The standard partial inverse to the half-plane inclusion is continuous
on its actual open upper-half-plane domain. -/
theorem continuousOn_halfPlaneOfComplex :
    ContinuousOn UpperHalfPlane.ofComplex {z : ℂ | 0 < z.im} := by
  apply UpperHalfPlane.isEmbedding_coe.continuousOn_iff.mpr
  apply continuousOn_id.congr
  intro z hz
  simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  rfl

/-- The literal complex expression of an actual half-plane homeomorphism
is continuous and injective on the original upper-half-plane domain. -/
theorem halfPlaneHomeomorph_planeMap_continuous_inj (F : ℍ ≃ₜ ℍ) :
    ContinuousOn (fun z : ℂ => (F (UpperHalfPlane.ofComplex z) : ℂ)) {z : ℂ | 0 < z.im} ∧
      InjOn (fun z : ℂ => (F (UpperHalfPlane.ofComplex z) : ℂ)) {z : ℂ | 0 < z.im} := by
  constructor
  · exact UpperHalfPlane.continuous_coe.comp_continuousOn
      (F.continuous.comp_continuousOn continuousOn_halfPlaneOfComplex)
  · intro z hz w hw he
    have hh := F.injective (UpperHalfPlane.ext he)
    have hh' := congrArg UpperHalfPlane.coe hh
    simpa only [UpperHalfPlane.ofComplex_apply_of_im_pos hz,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw] using hh'

/-- Every actual half-plane ambient isotopy ends in a map with positive
local winding in the same complex coordinate at each original point. -/
theorem hasPositiveLocalWindingAt_halfPlaneAmbientIsotopy
    (Φ : AmbientIsotopy ℍ) (p : ℍ) :
    HasPositiveLocalWindingAt
      (fun z : ℂ => (Φ.final (UpperHalfPlane.ofComplex z) : ℂ)) (p : ℂ) := by
  let H : ℝ → ℂ → ℂ := fun s z =>
    (Φ.toContinuousMap (projIcc 0 1 zero_le_one s, UpperHalfPlane.ofComplex z) : ℂ)
  have hc : ContinuousOn (Function.uncurry H)
      (Icc 0 1 ×ˢ {z : ℂ | 0 < z.im}) := by
    have ht : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
    have h₁ : ContinuousOn (fun x : ℝ × ℂ => projIcc 0 1 zero_le_one x.1)
        (Icc 0 1 ×ˢ {z : ℂ | 0 < z.im}) := (ht.comp continuous_fst).continuousOn
    have h₂ : ContinuousOn (fun x : ℝ × ℂ => UpperHalfPlane.ofComplex x.2)
        (Icc 0 1 ×ˢ {z : ℂ | 0 < z.im}) :=
      continuousOn_halfPlaneOfComplex.comp continuous_snd.continuousOn (fun _ hx => hx.2)
    exact UpperHalfPlane.continuous_coe.comp_continuousOn
      (Φ.toContinuousMap.continuous.comp_continuousOn (h₁.prodMk h₂))
  have hi : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (H s) {z : ℂ | 0 < z.im} := by
    intro s _
    have hh := (halfPlaneHomeomorph_planeMap_continuous_inj
      (Φ.homeomorph (projIcc 0 1 zero_le_one s))).2
    simpa only [H, Φ.homeomorph_apply] using hh
  have h0 : ∀ z ∈ {z : ℂ | 0 < z.im}, H 0 z = z := by
    intro z hz
    simp [H, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  have hh := hasPositiveLocalWindingAt_of_open_isotopy
    (isOpen_lt continuous_const Complex.continuous_im) p.im_pos H hc hi h0
  have hp1 : projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) := by ext; simp
  simpa only [H, hp1, Φ.final_apply] using hh

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
