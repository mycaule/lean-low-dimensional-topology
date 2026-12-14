/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.CrossRatioDistance
public import Mathlib.Topology.Order.IntermediateValue

/-! Distance-realizing Lipschitz coordinates with connected noncompact horocycles. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- Every logarithmic height level is the full horizontal line at its positive
exponential height, hence connected and noncompact in the actual half-plane. -/
theorem log_im_level_preconnected_noncompact (t : ℝ) :
    IsPreconnected {z : ℍ | Real.log z.im = t} ∧
      ¬ IsCompact {z : ℍ | Real.log z.im = t} := by
  let c : ℝ → ℍ := fun x => ⟨⟨x, Real.exp t⟩, Real.exp_pos t⟩
  have hc : Continuous c := by
    apply Continuous.upperHalfPlaneMk
    have he : (fun x : ℝ => (⟨x, Real.exp t⟩ : ℂ)) =
        (fun x : ℝ => (x : ℂ) + (Real.exp t : ℂ) * Complex.I) := by
      funext x
      exact (Complex.re_add_im (⟨x, Real.exp t⟩ : ℂ)).symm
    rw [he]
    fun_prop
  have hrange : range c = {z : ℍ | Real.log z.im = t} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact Real.log_exp t
    · intro hz
      refine ⟨z.re, ?_⟩
      apply UpperHalfPlane.ext
      apply Complex.ext
      · rfl
      change Real.exp t = z.im
      have h := congrArg Real.exp hz
      rw [Real.exp_log z.im_pos] at h
      exact h.symm
  refine ⟨hrange ▸ (isPreconnected_range hc), ?_⟩
  intro hcompact
  have himage : UpperHalfPlane.re '' {z : ℍ | Real.log z.im = t} = (univ : Set ℝ) := by
    apply eq_univ_of_forall
    intro x
    exact ⟨c x, Real.log_exp t, rfl⟩
  exact noncompact_univ ℝ (himage ▸ hcompact.image UpperHalfPlane.continuous_re)

/-- Homeomorphisms retain connectedness and noncompactness of every actual
logarithmic height level. -/
theorem log_im_homeomorph_level_preconnected_noncompact (h : ℍ ≃ₜ ℍ) (t : ℝ) :
    IsPreconnected {z : ℍ | Real.log (h z).im = t} ∧
      ¬ IsCompact {z : ℍ | Real.log (h z).im = t} := by
  let S : Set ℍ := {z | Real.log z.im = t}
  have hpreimage : {z : ℍ | Real.log (h z).im = t} = h.symm '' S := by
    ext z
    constructor
    · intro hz
      exact ⟨h z, hz, h.symm_apply_apply z⟩
    · rintro ⟨w, hw, rfl⟩
      simpa only [mem_ofPred_eq, h.apply_symm_apply] using (show Real.log w.im = t from hw)
  have hbase := log_im_level_preconnected_noncompact t
  refine ⟨hpreimage ▸ hbase.1.image h.symm h.symm.continuous.continuousOn, ?_⟩
  intro hc
  have himage : h '' {z : ℍ | Real.log (h z).im = t} = S := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      exact ⟨h.symm z, by simpa only [mem_ofPred_eq, h.apply_symm_apply] using
        (show Real.log z.im = t from hz), h.apply_symm_apply z⟩
  apply hbase.2
  change IsCompact S
  rw [← himage]
  exact hc.image h.continuous

/-- A height coordinate can realize the distance between any specified two
points, while retaining connected noncompact level sets everywhere. -/
theorem exists_distance_realizing_horocycle_coordinate (p q : ℍ) :
    ∃ f : ℍ → ℝ, LipschitzWith 1 f ∧ f q - f p = dist p q ∧
      ∀ t : ℝ, IsPreconnected {z | f z = t} ∧ ¬ IsCompact {z | f z = t} := by
  have hnormal : ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      (A • p).re = (A • q).re ∧ (A • p).im ≤ (A • q).im := by
    by_cases hpq : p = q
    · exact ⟨1, by simp [hpq], by simp [hpq]⟩
    · obtain ⟨A, hp, hq, hi⟩ := exists_sl2_ordered_imaginary p q hpq
      exact ⟨A, hp.trans hq.symm, hi.le⟩
  obtain ⟨A, hre, him⟩ := hnormal
  let f : ℍ → ℝ := fun z => Real.log (A • z).im
  have hLip : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    simpa only [NNReal.coe_one, one_mul, (isometry_smul ℍ A).dist_eq] using
      UpperHalfPlane.dist_log_im_le (A • z) (A • w)
  refine ⟨f, hLip, ?_, log_im_homeomorph_level_preconnected_noncompact (Homeomorph.smul A)⟩
  calc
    f q - f p = dist (f p) (f q) := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (A • p).im_pos him))]
      ring
    _ = dist (A • p) (A • q) := (UpperHalfPlane.dist_of_re_eq hre).symm
    _ = dist p q := (isometry_smul ℍ A).dist_eq p q

/-- A continuous real function with noncompact connected levels takes every
value attained in a relatively compact set also on that set's frontier. -/
theorem image_subset_image_frontier_of_noncompact_levels
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (f : Y → ℝ) (hf : Continuous f)
    (hlevels : ∀ t : ℝ, IsPreconnected {z | f z = t} ∧ ¬ IsCompact {z | f z = t})
    (U : Set Y) (hU : IsCompact (closure U)) : f '' U ⊆ f '' frontier U := by
  rintro t ⟨x, hx, hxt⟩
  by_contra hnone
  have hn (z : Y) (hz : f z = t) : z ∉ frontier U := by
    intro hzU
    exact hnone ⟨z, hzU, hz⟩
  have hxint : x ∈ interior U := by
    by_contra hxnot
    exact hn x hxt ⟨subset_closure hx, hxnot⟩
  have hsub : {z | f z = t} ⊆ interior U := by
    apply (hlevels t).1.subset_of_closure_inter_subset isOpen_interior ⟨x, hxt, hxint⟩
    rintro z ⟨hzcl, hz⟩
    by_contra hzint
    exact hn z hz ⟨closure_mono interior_subset hzcl, hzint⟩
  exact (hlevels t).2 (hU.of_isClosed_subset (isClosed_eq hf continuous_const)
    (hsub.trans (interior_subset.trans subset_closure)))

/-- On a relatively compact connected half-plane set the coordinate realizes
the two-point distance and every intervening height on the actual frontier. -/
theorem exists_distance_realizing_frontier_coordinate
    (p q : ℍ) (U : Set ℍ) (hconn : IsPreconnected U)
    (hcompact : IsCompact (closure U)) (hp : p ∈ U) (hq : q ∈ U) :
    ∃ f : ℍ → ℝ, LipschitzWith 1 f ∧ f q - f p = dist p q ∧
      Icc (f p) (f q) ⊆ f '' frontier U := by
  obtain ⟨f, hLip, hdist, hlevels⟩ := exists_distance_realizing_horocycle_coordinate p q
  exact ⟨f, hLip, hdist, (hconn.intermediate_value hp hq hLip.continuous.continuousOn).trans
    (image_subset_image_frontier_of_noncompact_levels f hLip.continuous hlevels U hcompact)⟩

end LowDimensionalTopology.Geometry.Hyperbolic
