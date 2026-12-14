/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalDiscIsotopyTransport

/-! The actual transported half-plane isotopy fixes every native ideal
endpoint. This retains the labelled endpoints of all other actual curves,
without replacing the curves or exchanging their time directions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped UpperHalfPlane unitInterval OnePoint

namespace LowDimensionalTopology.Geometry.Teichmuller
open Hyperbolic TauCeti

/-- Every native ideal limit is unchanged by the final map of an actual
boundary-fixed closed-disc isotopy transported through Cayley. -/
theorem canonicalDiscIsotopyToHalfPlane_preserves_ideal_limit
    (Φ : AmbientIsotopy CanonicalClosedDisc)
    (hfix : ∀ t : I, ∀ u : CanonicalClosedDisc, ‖(u : ℂ)‖ = 1 → Φ.toContinuousMap (t, u) = u)
    {ι : Type*} {l : Filter ι} (f : ι → ℍ) {ξ : OnePoint ℂ}
    (hξ : ξ ∈ halfPlaneIdealBoundary)
    (hf : Tendsto (fun r => ((f r : ℂ) : OnePoint ℂ)) l (𝓝 ξ)) :
    Tendsto (fun r => (((canonicalDiscIsotopyToHalfPlane Φ hfix).finalHomeomorph (f r) : ℂ) :
      OnePoint ℂ)) l (𝓝 ξ) := by
  obtain ⟨c, hc, he⟩ := (idealBoundary_cayley_iff ξ).mp hξ
  have hn : ‖c‖ = 1 := mem_sphere_zero_iff_norm.mp hc
  let cc : CanonicalClosedDisc := ⟨c, mem_closedBall_zero_iff.mpr hn.le⟩
  let dc : ι → CanonicalClosedDisc := fun r =>
    ⟨(cayleyHomeomorph (f r) : ℂ),
      mem_closedBall_zero_iff.mpr (cayleyHomeomorph (f r)).norm_lt_one.le⟩
  have hC : Tendsto (fun r => ((cayleyHomeomorph (f r) : ℂ) : OnePoint ℂ)) l (𝓝 (c : OnePoint ℂ)) := by
    have hh := (extendedCayley.continuous.tendsto ξ).comp hf
    rw [← he] at hh
    exact hh.congr fun r => extendedCayley_coe _ (cayley_denom_ne_zero (f r))
  have hd : Tendsto dc l (𝓝 cc) := tendsto_subtype_rng.mpr
    (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.mpr hC)
  have hΦ := (Φ.homeomorph (1 : I)).continuous.tendsto cc |>.comp hd
  have hΦcc : Φ.homeomorph (1 : I) cc = cc := by
    rw [AmbientIsotopy.homeomorph_apply]
    exact hfix 1 cc hn
  rw [hΦcc] at hΦ
  have hE := (OnePoint.continuous_coe.comp continuous_subtype_val).tendsto cc |>.comp hΦ
  have hInv := (extendedCayley.symm.continuous.tendsto (c : OnePoint ℂ)).comp hE
  have hInvc : extendedCayley.symm (c : OnePoint ℂ) = ξ := by
    rw [he, extendedCayley.symm_apply_apply]
  rw [hInvc] at hInv
  refine hInv.congr fun r => ?_
  simp only [Function.comp_apply]
  apply extendedCayley.injective
  rw [extendedCayley.apply_symm_apply]
  rw [extendedCayley_coe _ (cayley_denom_ne_zero _)]
  apply congrArg (fun z : ℂ => (z : OnePoint ℂ))
  change (Φ.homeomorph (1 : I) (dc r) : ℂ) =
    (cayleyHomeomorph ((canonicalDiscIsotopyToHalfPlane Φ hfix).finalHomeomorph (f r)) : ℂ)
  rw [AmbientIsotopy.homeomorph_apply, AmbientIsotopy.finalHomeomorph_apply,
    AmbientIsotopy.final_apply, canonicalDiscIsotopyToHalfPlane_cayley]

end LowDimensionalTopology.Geometry.Teichmuller
