/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNSeamLiftSideIndependence
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.PantsPeripheralContractionFrame
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPeripheralCuffConjugacy

/-! A real SL conjugacy between two positive full-period dilation clocks
preserves their actual left and right half-planes. Combined with the true
same-loop deck conjugator and actual lift uniqueness, this removes all
positive-normalizer and lift choices from an original seam's side. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian

/-- A conjugator between positive logarithmic dilation clocks is diagonal
and preserves both strict physical sides of their oriented axes. -/
theorem positive_dilation_conjugator_re_sign
    (P : Matrix.SpecialLinearGroup (Fin 2) ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hP : realSLMobius (P * hLogDilationSL a * P⁻¹) = realSLMobius (hLogDilationSL b))
    (z : ℍ) :
    ((P • z).re < 0 ↔ z.re < 0) ∧ (0 < (P • z).re ↔ 0 < z.re) := by
  have he : P * hLogDilationSL a * P⁻¹ = hLogDilationSL b :=
    realSL_positive_trace_eq_of_projection_eq _ _ (by
      rw [hSL_trace_conjugation]
      simpa [hLogDilationSL, Matrix.trace_fin_two] using
        add_pos (Real.exp_pos a) (Real.exp_pos (-a))) (by
      simpa [hLogDilationSL, Matrix.trace_fin_two] using
        add_pos (Real.exp_pos b) (Real.exp_pos (-b))) hP
  have hmul : P * hLogDilationSL a = hLogDilationSL b * P := by
    calc
      _ = (P * hLogDilationSL a * P⁻¹) * P := by group
      _ = _ := congrArg (fun C => C * P) he
  have hmat : P.val * (hLogDilationSL a).val = (hLogDilationSL b).val * P.val :=
    congrArg Subtype.val hmul
  have h01 := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℝ => C 0 1) hmat
  have h10 := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℝ => C 1 0) hmat
  simp [hLogDilationSL, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
  have hd01 : 0 < Real.exp b - Real.exp (-a) := sub_pos.mpr
    (Real.exp_lt_exp.mpr (by linarith))
  have hd10 : 0 < Real.exp a - Real.exp (-b) := sub_pos.mpr
    (Real.exp_lt_exp.mpr (by linarith))
  have hp01 : P.val 0 1 = 0 := by
    exact (mul_eq_zero.mp (show P.val 0 1 * (Real.exp b - Real.exp (-a)) = 0 by
      nlinarith only [h01])).resolve_right hd01.ne'
  have hp10 : P.val 1 0 = 0 := by
    exact (mul_eq_zero.mp (show P.val 1 0 * (Real.exp a - Real.exp (-b)) = 0 by
      nlinarith only [h10])).resolve_right hd10.ne'
  have hdet : P.val 0 0 * P.val 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hp01, hp10, zero_mul, sub_zero] using P.property
  have hk : 0 < P.val 0 0 / P.val 1 1 := by
    apply div_pos_iff.mpr
    apply mul_pos_iff.mp
    rw [hdet]
    exact zero_lt_one
  have hform : ((P • z : ℍ) : ℂ) = ((P.val 0 0 / P.val 1 1 : ℝ) : ℂ) * z := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Algebra.algebraMap_self_apply, hp01, hp10, Complex.ofReal_zero,
      zero_mul, zero_add, add_zero, Complex.ofReal_div]
    ring
  have hre : (P • z).re = (P.val 0 0 / P.val 1 1) * z.re := by
    have hh := congrArg Complex.re hform
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, UpperHalfPlane.coe_re] using hh
  rw [hre]
  constructor
  · simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hk :
      (P.val 0 0 / P.val 1 1) * z.re < (P.val 0 0 / P.val 1 1) * 0 ↔ z.re < 0)
  · simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hk :
      (P.val 0 0 / P.val 1 1) * 0 < (P.val 0 0 / P.val 1 1) * z.re ↔ 0 < z.re)

/-- The actual side of a lifted path starting on an embedded original
cuff is independent of the full covering matrix, its positive normalizer,
the chosen uniformization subgroup and the chosen continuous lift. Both
matrices cover the same oriented original full period. -/
theorem original_positive_normalized_path_lifts_same_side
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ₁ Γ₂ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp₁ : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ₁ M.halfPlaneCover)
    (hp₂ : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ₂ M.halfPlaneCover)
    (A₁ Q₁ A₂ Q₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (s₁ s₂ : ℝ) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hA₁ : A₁ ∈ Γ₁) (hA₂ : A₂ ∈ Γ₂)
    (hcov₁ : LiZhongQC.Covers M.halfPlaneCover A₁ q.toLoop)
    (hcov₂ : LiZhongQC.Covers M.halfPlaneCover A₂ q.toLoop)
    (hQ₁ : realSLMobius (Q₁ * A₁ * Q₁⁻¹) = realSLMobius (hLogDilationSL s₁))
    (hQ₂ : realSLMobius (Q₂ * A₂ * Q₂⁻¹) = realSLMobius (hLogDilationSL s₂))
    (α : C(I, X)) (v w : C(I, ℍ))
    (hv : ∀ t, LiZhongQC.adjustProjection M.halfPlaneCover Q₁ (v t) = α t)
    (hw : ∀ t, LiZhongQC.adjustProjection M.halfPlaneCover Q₂ (w t) = α t)
    (hv0 : (v 0).re = 0) (hw0 : (w 0).re = 0) (t : I) :
    ((v t).re < 0 ↔ (w t).re < 0) ∧ (0 < (v t).re ↔ 0 < (w t).re) := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  have ha₁ : A₁ ∈ Γ := (hΓ A₁).mpr (LiZhongQC.s30a_p_smul hp₁ hA₁)
  have ha₂ : A₂ ∈ Γ := (hΓ A₂).mpr (LiZhongQC.s30a_p_smul hp₂ hA₂)
  obtain ⟨C, hC, hCA⟩ := original_covers_same_loop_projective_conjugacy hp A₁ A₂ ha₁ ha₂
    q.toLoop hcov₁ hcov₂
  let P := Q₂ * C * Q₁⁻¹
  have hmat : P * (Q₁ * A₁ * Q₁⁻¹) * P⁻¹ = Q₂ * (C * A₁ * C⁻¹) * Q₂⁻¹ := by
    dsimp only [P]
    group
  have hP : realSLMobius (P * hLogDilationSL s₁ * P⁻¹) =
      realSLMobius (hLogDilationSL s₂) := by
    calc
      _ = realSLMobius (P * (Q₁ * A₁ * Q₁⁻¹) * P⁻¹) := by
        simpa only [map_mul, map_inv] using
          congrArg (fun B => realSLMobius P * B * (realSLMobius P)⁻¹) hQ₁.symm
      _ = realSLMobius (Q₂ * (C * A₁ * C⁻¹) * Q₂⁻¹) := congrArg realSLMobius hmat
      _ = realSLMobius (Q₂ * A₂ * Q₂⁻¹) := by
        simp only [map_mul, map_inv] at hCA ⊢
        exact congrArg (fun B => realSLMobius Q₂ * B * (realSLMobius Q₂)⁻¹) hCA
      _ = _ := hQ₂
  let u : C(I, ℍ) := ⟨fun a => P • v a, (continuous_const_smul P).comp v.continuous⟩
  have hu (a : I) : LiZhongQC.adjustProjection M.halfPlaneCover Q₂ (u a) = α a := by
    change M.halfPlaneCover (Q₂⁻¹ • ((Q₂ * C * Q₁⁻¹) • v a)) = α a
    simp only [mul_smul, inv_smul_smul]
    rw [LiZhongQC.s30a_p_smul hp hC]
    exact hv a
  have hu0 : (u 0).re = 0 := by
    have hsign := positive_dilation_conjugator_re_sign P s₁ s₂ hs₁ hs₂ hP (v 0)
    by_contra hn
    rcases lt_or_gt_of_ne hn with hn | hn
    · have hh := hsign.1.mp hn
      rw [hv0] at hh
      exact lt_irrefl _ hh
    · have hh := hsign.2.mp hn
      rw [hv0] at hh
      exact lt_irrefl _ hh
  have hside := original_normalized_path_lifts_same_side q hq hp A₂ Q₂ s₂ hs₂
    ha₂ hcov₂ hQ₂ α u w hu hw hu0 hw0 t
  have hsign := positive_dilation_conjugator_re_sign P s₁ s₂ hs₁ hs₂ hP (v t)
  exact ⟨hsign.1.symm.trans hside.1, hsign.2.symm.trans hside.2⟩

end LowDimensionalTopology.Geometry.Teichmuller
