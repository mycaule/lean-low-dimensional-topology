/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.MonotoneCoordinateWinding
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.LocalWindingSign

/-! # Reversing the transverse coordinate of a negative local homeomorphism -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ComplexConjugate

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis

private theorem one_sub_positiveLocalWinding (p : ℂ) :
    HasPositiveLocalWindingAt (fun z : ℂ => 1 - z) p := by
  have hid : HasPositiveLocalWindingAt (id : ℂ → ℂ) p := by
    convert monotone_coordinates_positiveLocalWinding id id continuous_id continuous_id
      (fun _ _ h => h) (fun _ _ h => h) p using 1
    ext z
    exact Complex.ext rfl rfl
  have hA : DifferentiableOn ℂ (fun z : ℂ => 1 - z) univ := by
    intro z _
    exact ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).differentiableWithinAt
  simpa only [Function.comp_id] using hid.postcomp_holomorphic isOpen_univ (mem_univ p)
    continuous_id.continuousOn Function.injective_id.injOn isOpen_univ (mem_univ p)
    hA (by simp)

/-- A local homeomorphism with winding minus one becomes positive after
reflecting the transverse coordinate about the middle of the strip. -/
theorem HasLocalWindingAt.precomp_heightReflection_positive
    {F : OpenPartialHomeomorph ℂ ℂ} {p : ℂ}
    (hp : 1 - conj p ∈ F.source)
    (hw : HasLocalWindingAt F (1 - conj p) (-1)) :
    HasPositiveLocalWindingAt (fun z : ℂ => F (1 - conj z)) p := by
  let K : ℂ → ℂ := fun z => 1 - z
  let V := conj ⁻¹' F.source
  have hV : IsOpen V := F.open_source.preimage Complex.continuous_conj
  have hKp : K p ∈ V := by
    simpa only [K, V, mem_preimage, map_sub, map_one] using hp
  have hpre : HasPositiveLocalWindingAt (F ∘ conj) (K p) := by
    apply hasLocalWindingAt_one_iff.mp
    simpa only [neg_neg, map_sub, map_one, Complex.conj_conj, K] using hw.precomp_conj
  have hcont : ContinuousOn (F ∘ conj) V :=
    F.continuousOn.comp Complex.continuous_conj.continuousOn (fun _ hz => hz)
  have hinj : InjOn (F ∘ conj) V := by
    intro z hz w hw' he
    have hconj := F.injOn hz hw' he
    simpa only [Complex.conj_conj] using congrArg conj hconj
  have hKinj : Function.Injective K := fun _ _ h => sub_right_inj.mp h
  have hcompose := (one_sub_positiveLocalWinding p).comp hpre isOpen_univ (mem_univ p)
    (continuous_const.sub continuous_id).continuousOn hKinj.injOn hV hKp hcont hinj
  simpa only [Function.comp_def, K, map_sub, map_one] using hcompose

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
