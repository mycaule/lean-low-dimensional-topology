module
public import LowDimensionalTopology.Geometry.Fuchsian.Displacement.EllipticFree.EllipticFreeSimpleHyperbolicBounds
public import LowDimensionalTopology.External.LiZhongQC.Ch08.S30_ModularGroupDiscontinuity

/-! A nonidentity deck transformation in a free half-plane action preserving
a genuine complete line is hyperbolic. The existing free-action trace bound
excludes elliptics, and the actual endpoint pair excludes parabolics. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Mobius Fuchsian DiscreteGroups

/-- A true complete invariant line rules out the parabolic alternative. -/
theorem realSL_not_parabolic_of_invariant_line
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (L : HalfPlaneLine)
    (hL : (A • · : ℍ → ℍ) '' L.carrier = L.carrier) :
    ¬ MobiusParabolic (realSLMobius A) := by
  obtain ⟨q, hq⟩ := L.exists_SL_normalizer
  have hqL : (q • · : ℍ → ℍ) '' L.carrier = (HalfPlaneLine.vertical 0).carrier := by
    have hh := congrArg HalfPlaneLine.carrier hq
    rw [L.realGLMap_carrier] at hh
    exact hh
  have hqi : (q⁻¹ • · : ℍ → ℍ) '' (HalfPlaneLine.vertical 0).carrier = L.carrier := by
    rw [← hqL, image_image]
    simp only [inv_smul_smul, image_id']
  let B := q * A * q⁻¹
  have hBline : (B • · : ℍ → ℍ) '' (HalfPlaneLine.vertical 0).carrier =
      (HalfPlaneLine.vertical 0).carrier := by
    have he : (B • · : ℍ → ℍ) = (q • · : ℍ → ℍ) ∘ (A • · : ℍ → ℍ) ∘ (q⁻¹ • · : ℍ → ℍ) := by
      funext z
      exact mul_smul _ _ z |>.trans (mul_smul q A (q⁻¹ • z))
    rw [he, image_comp, image_comp, hqi, hL, hqL]
  intro hp
  have hA := hp.1
  have hB : realSLMobius B ≠ 1 := by
    intro hb
    apply hA
    have hh := congrArg (fun f : complexMobiusGroup => (realSLMobius q)⁻¹ * f * realSLMobius q) hb
    simpa [B, map_mul, map_inv, mul_assoc] using hh
  apply mobiusPair_no_parabolic (realSLMobius B) (hSL_axis0_preserver_mem_pairStabilizer B hBline)
  apply (realSLMobius_parabolic_iff B hB).mpr
  change (Matrix.trace (q * A * q⁻¹).val) ^ 2 = 4
  rw [hSL_trace_conjugation]
  exact (realSLMobius_parabolic_iff A hA).mp hp

/-- Nontrivial freely acting elements preserving an actual whole line have
strictly hyperbolic trace, without a compactness or axis certificate. -/
theorem realSL_trace_sq_gt_four_of_free_invariant_line
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hfree : LiZhongQC.ActsFreely Γ)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hAΓ : A ∈ Γ)
    (hA : realSLMobius A ≠ 1) (L : HalfPlaneLine)
    (hL : (A • · : ℍ → ℍ) '' L.carrier = L.carrier) :
    4 < (Matrix.trace A.val) ^ 2 := by
  have h₁ : A ≠ 1 := by intro he; exact hA (by rw [he, map_one])
  have h₂ : A ≠ -1 := by intro he; exact hA (by rw [he, realSLMobius_neg, map_one])
  have hbound := LiZhongQC.two_le_abs_slTrace_of_actsFreely hfree hAΓ h₁ h₂
  have hsq : 4 ≤ (Matrix.trace A.val) ^ 2 := by
    have hb : 2 ≤ |Matrix.trace A.val| := by
      simpa only [LiZhongQC.slTrace, Matrix.trace_fin_two] using hbound
    nlinarith [sq_abs (Matrix.trace A.val)]
  have hne : (Matrix.trace A.val) ^ 2 ≠ 4 := by
    intro he
    exact realSL_not_parabolic_of_invariant_line A L hL ((realSLMobius_parabolic_iff A hA).mpr he)
  exact lt_of_le_of_ne hsq hne.symm

end LowDimensionalTopology.Geometry.Hyperbolic
