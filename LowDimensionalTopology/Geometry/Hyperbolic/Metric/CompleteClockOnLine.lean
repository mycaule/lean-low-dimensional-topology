/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.CommonOrthogonals

/-! A complete real isometry contained in an actual line parametrizes the
whole line, as needed by clocks constructed from actual Lorentz normals. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Hyperbolic

private theorem real_isometry_onto (f : ℝ → ℝ) (hf : Isometry f) : Function.Surjective f := by
  have hstep : |f 1 - f 0| = 1 := by
    simpa only [Real.dist_eq, sub_zero, abs_one] using hf.dist_eq 1 0
  have hs (t : ℝ) : (f t - f 0) ^ 2 = t ^ 2 ∧ (f t - f 1) ^ 2 = (t - 1) ^ 2 := by
    have h₀ := hf.dist_eq t 0
    have h₁ := hf.dist_eq t 1
    simp only [Real.dist_eq, sub_zero] at h₀ h₁
    exact ⟨(sq_abs _).symm.trans ((congrArg (fun z : ℝ => z ^ 2) h₀).trans (sq_abs _)),
      (sq_abs _).symm.trans ((congrArg (fun z : ℝ => z ^ 2) h₁).trans (sq_abs _))⟩
  rcases (abs_eq (show 0 ≤ (1 : ℝ) by norm_num)).mp hstep with h | h
  · have he (t : ℝ) : f t = t + f 0 := by
      obtain ⟨h₀, h₁⟩ := hs t
      have hh : f 1 = f 0 + 1 := by linarith
      rw [hh] at h₁
      nlinarith
    intro y
    exact ⟨y - f 0, by rw [he]; ring⟩
  · have he (t : ℝ) : f t = f 0 - t := by
      obtain ⟨h₀, h₁⟩ := hs t
      have hh : f 1 = f 0 - 1 := by linarith
      rw [hh] at h₁
      nlinarith
    intro y
    exact ⟨f 0 - y, by rw [he]; ring⟩

/-- No proper subset of an actual complete line contains the image of a
whole real isometry. Both orientations and all genuine original points remain. -/
theorem HalfPlaneLine.range_eq_of_isometry (L : HalfPlaneLine) (γ : ℝ → ℍ)
    (hγ : Isometry γ) (hmem : ∀ t, γ t ∈ L.carrier) : range γ = L.carrier := by
  obtain ⟨g, _, hL⟩ := L.exists_normalizer
  let δ : ℝ → ℝ := fun t => Real.log (g • γ t).im
  have he (t : ℝ) : imaginaryAxisParam (δ t) = g • γ t := by
    apply UpperHalfPlane.ext_re_im
    · exact (hL.subset (hmem t)).symm
    · exact Real.exp_log (g • γ t).im_pos
  have hδ : Isometry δ := by
    apply Isometry.of_dist_eq
    intro s t
    calc
      dist (δ s) (δ t) = dist (imaginaryAxisParam (δ s)) (imaginaryAxisParam (δ t)) :=
        (imaginaryAxisParam_isometry.dist_eq _ _).symm
      _ = dist (g • γ s) (g • γ t) := by rw [he, he]
      _ = dist (γ s) (γ t) := realGL_distance _ _ _
      _ = dist s t := hγ.dist_eq _ _
  refine subset_antisymm (by rintro _ ⟨t, rfl⟩; exact hmem t) ?_
  intro z hz
  obtain ⟨t, ht⟩ := real_isometry_onto δ hδ (Real.log (g • z).im)
  refine ⟨t, ?_⟩
  apply (realGL_isometry g).injective
  change g • γ t = g • z
  rw [← he, ht]
  apply UpperHalfPlane.ext_re_im
  · exact (hL.subset hz).symm
  · exact Real.exp_log (g • z).im_pos

/-- The full unit-speed geodesic condition follows from actual isometry and
containment in the specified genuine line. -/
theorem HalfPlaneLine.isHGeodesicParam_of_isometry (L : HalfPlaneLine) (γ : ℝ → ℍ)
    (hγ : Isometry γ) (hmem : ∀ t, γ t ∈ L.carrier) : IsHGeodesicParam γ :=
  ⟨hγ, (L.range_eq_of_isometry γ hγ hmem).symm ▸ L.isHLine⟩

end LowDimensionalTopology.Geometry.Hyperbolic
