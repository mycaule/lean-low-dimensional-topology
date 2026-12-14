/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.HyperbolicAnalyticParameterFrame
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffNormalizerClock

/-!
# The same full-period action of the analytic parameter frame

The raw eigenvalues determine the actual positive dilation of the SAME
special-linear word.  Its logarithm is the full original BV cuff length
as soon as that word has the actual `Covers` relation with the cuff loop.
Neither a primitive axis generator nor an arclength clock is an input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane Topology

namespace LowDimensionalTopology.Geometry.Teichmuller

open Hyperbolic Mobius Surfaces

/-- A scalar diagonal identity gives the genuine dilation action, with
the scalar cancelled projectively rather than assumed positive. -/
theorem SL_action_eq_dilation_of_scaled_diagonal
    (B : Matrix.SpecialLinearGroup (Fin 2) ℝ) (q p m : ℝ)
    (hq : q ≠ 0) (hp : 0 < p) (hm : 0 < m)
    (hdiag : q • B.val = !![p, 0; 0, m]) (z : ℍ) :
    B • z = verticalDilationSL (p / m) (div_pos hp hm) • z := by
  have h₀₀ : q * B 0 0 = p := by
    simpa using congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) hdiag
  have h₁₁ : q * B 1 1 = m := by
    simpa using congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 1) hdiag
  have h₀₁ : B 0 1 = 0 := by
    have h : q * B 0 1 = 0 := by
      simpa using congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 1) hdiag
    exact (mul_eq_zero.mp h).resolve_left hq
  have h₁₀ : B 1 0 = 0 := by
    have h : q * B 1 0 = 0 := by
      simpa using congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 0) hdiag
    exact (mul_eq_zero.mp h).resolve_left hq
  have hden : B 1 1 ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at h₁₁
    exact hm.ne' h₁₁.symm
  have hratio : B 0 0 / B 1 1 = p / m := by
    rw [← h₀₀, ← h₁₁, mul_div_mul_left _ _ hq]
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, verticalDilationSL_coe]
  simp only [Algebra.algebraMap_self_apply, h₀₁, h₁₀,
    Complex.ofReal_zero, zero_mul, zero_add, add_zero]
  rw [mul_div_right_comm, ← Complex.ofReal_div, hratio]

/-- A fixed raw representative and its genuine determinant-one frame
give the actual expanding action of the same original SL transformation. -/
theorem raw_parameter_frame_dilation_action
    (A : Matrix (Fin 2) (Fin 2) ℝ)
    (S E : Matrix.SpecialLinearGroup (Fin 2) ℝ) (q p m : ℝ)
    (hq : q ≠ 0) (hraw : A = q • S.val) (hp : 0 < p) (hm : 0 < m)
    (hdiag : E⁻¹.val * A * E.val = !![p, 0; 0, m]) (z : ℍ) :
    (E⁻¹ * S * E) • z = verticalDilationSL (p / m) (div_pos hp hm) • z := by
  apply SL_action_eq_dilation_of_scaled_diagonal _ q p m hq hp hm
  simpa only [hraw, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.SpecialLinearGroup.coe_mul] using hdiag

/-- Its logarithmic parameter translates positively along the actual
normalizer geodesic of the same constructed parameter frame. -/
theorem raw_parameter_frame_normalizer_period
    (A : Matrix (Fin 2) (Fin 2) ℝ)
    (S E : Matrix.SpecialLinearGroup (Fin 2) ℝ) (q p m : ℝ)
    (hq : q ≠ 0) (hraw : A = q • S.val) (hm : 0 < m) (hgap : m < p)
    (hdiag : E⁻¹.val * A * E.val = !![p, 0; 0, m]) :
    0 < Real.log (p / m) ∧
      ∀ t : ℝ,
        normalizerGeodesic (Matrix.SpecialLinearGroup.mapGL ℝ E⁻¹)
          (t + Real.log (p / m)) =
        S • normalizerGeodesic (Matrix.SpecialLinearGroup.mapGL ℝ E⁻¹) t := by
  have hp : 0 < p := hm.trans hgap
  have hk : 0 < p / m := div_pos hp hm
  have hlarge : 1 < p / m := (one_lt_div hm).mpr hgap
  refine ⟨Real.log_pos hlarge, ?_⟩
  intro t
  have himag : imaginaryAxisParam (t + Real.log (p / m)) =
      verticalDilationSL (p / m) hk • imaginaryAxisParam t := by
    apply UpperHalfPlane.ext
    rw [imaginaryAxisParam_coe, verticalDilationSL_coe, imaginaryAxisParam_coe,
      Real.exp_add, Real.exp_log hk, Complex.ofReal_mul]
    ring
  have hact := raw_parameter_frame_dilation_action A S E q p m hq hraw hp hm hdiag
    (imaginaryAxisParam t)
  have hnorm (u : ℝ) :
      normalizerGeodesic (Matrix.SpecialLinearGroup.mapGL ℝ E⁻¹) u = E • imaginaryAxisParam u := by
    rw [normalizerGeodesic, ← map_inv, inv_inv]
    rfl
  rw [hnorm, hnorm]
  apply (hSLIsometry E⁻¹).injective
  change E⁻¹ • (E • imaginaryAxisParam (t + Real.log (p / m))) =
    E⁻¹ • (S • (E • imaginaryAxisParam t))
  rw [inv_smul_smul, himag, ← hact]
  simp only [mul_smul]

end LowDimensionalTopology.Geometry.Teichmuller

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic Mobius Teichmuller

/-- An actual `Covers` relation identifies the frame's entire expanding
period with the original cuff's full BV period.  The caller supplies no
clock or period-identification certificate. -/
theorem OriginalClosedGeodesic.full_period_of_raw_parameter_frame
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (cuff : OriginalClosedGeodesic M)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hcover : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (S E : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hSΓ : S ∈ Γ)
    (hS : realSLMobius S ≠ 1) (ht : 4 < (Matrix.trace S.val) ^ 2)
    (hcovers : LiZhongQC.Covers M.halfPlaneCover S cuff.toLoop)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (q p m : ℝ)
    (hq : q ≠ 0) (hraw : A = q • S.val) (hm : 0 < m) (hgap : m < p)
    (hdiag : E⁻¹.val * A * E.val = !![p, 0; 0, m]) :
    Real.log (p / m) = cuff.length.toReal ∧
      ∀ t : ℝ,
        normalizerGeodesic (Matrix.SpecialLinearGroup.mapGL ℝ E⁻¹)
          (t + cuff.length.toReal) =
        S • normalizerGeodesic (Matrix.SpecialLinearGroup.mapGL ℝ E⁻¹) t := by
  obtain ⟨hT, hact⟩ := raw_parameter_frame_normalizer_period A S E q p m hq hraw hm hgap hdiag
  have hn : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ E⁻¹).val.det := by
    simpa only [← Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.det_mapGL,
      Units.val_one] using (show (0 : ℝ) < 1 from zero_lt_one)
  obtain ⟨_κ, _hκc, _hκm, _hproj, _hperiod, hlength⟩ :=
    cuff.exists_normalizer_arclength_clock_of_covers hcover S hSΓ hS ht hcovers
      (Matrix.SpecialLinearGroup.mapGL ℝ E⁻¹) hn (Real.log (p / m)) hT hact
  exact ⟨hlength, fun t => hlength ▸ hact t⟩

end LowDimensionalTopology.Geometry.Surfaces
