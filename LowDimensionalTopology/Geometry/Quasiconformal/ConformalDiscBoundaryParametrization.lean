/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.ConformalClosedDiscLogIncrement
public import LowDimensionalTopology.Geometry.Quasiconformal.IntrinsicQuadrilateralData
public import LowDimensionalTopology.External.LiZhongQC.Lemmas.NielsenBoundary

/-! Positive winding of the actual rotated conformal-disc boundary. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Metric
open scoped Real

namespace LowDimensionalTopology.Geometry.Quasiconformal
open Auxiliary.Analysis LiZhongQC

/-- Increasing boundary angles in one full-turn window give the original
positive Jordan vertex order through the supplied conformal-disc coordinate. -/
theorem conformalDiscBoundary_positiveJordanOrder
    {D : Set ℂ} {A : ℂ → ℂ} (hAc : ContinuousOn A (closedBall 0 1))
    (hAi : InjOn A (closedBall 0 1)) (hA : IsConformalOnto A unitDisc D)
    (hfr : A '' sphere 0 1 = frontier D)
    {v : Fin 4 → ExtPlane} {s : Fin 4 → ℝ} (hs : StrictMono s)
    (hwindow : s 3 < s 0 + 2 * π)
    (hv : ∀ i, v i = (A (Complex.exp (s i * I)) : ExtPlane)) :
    HasPositiveJordanVertexOrder D v := by
  let rot : Circle ≃ₜ Circle := Homeomorph.mulLeft (Circle.exp (s 0))
  let γ : Circle → ℂ := fun z => A (rot z)
  have hcircle (z : Circle) : (z : ℂ) ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, Circle.norm_coe]
  have hγc : Continuous γ := hAc.comp_continuous
    (continuous_subtype_val.comp rot.continuous) (fun z => hcircle (rot z))
  have hγi : Function.Injective γ := by
    intro z w heq
    exact rot.injective (Circle.coe_injective (hAi (hcircle (rot z)) (hcircle (rot w)) heq))
  have hγrange : range γ = frontier D := by
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      rw [← hfr]
      exact ⟨rot z, mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _), rfl⟩
    · intro hw
      rw [← hfr] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      obtain ⟨ζ, hζ⟩ := s24q_nb_circ_of_norm (mem_sphere_zero_iff_norm.mp hz)
      refine ⟨rot.symm ζ, ?_⟩
      simp only [γ, rot.apply_symm_apply, hζ]
  let t : Fin 4 → ℝ := fun i => (s i - s 0) / (2 * π)
  have hπ : 0 < 2 * π := by positivity
  have ht : StrictMono t := fun i j hij =>
    (div_lt_div_iff_of_pos_right hπ).mpr (sub_lt_sub_right (hs hij) _)
  have htmem : ∀ i, 0 ≤ t i ∧ t i < 1 := by
    intro i
    constructor
    · exact div_nonneg (sub_nonneg.mpr (hs.monotone (Fin.zero_le i))) hπ.le
    · apply (div_lt_one hπ).mpr
      have hsi : s i ≤ s 3 := hs.monotone (by omega)
      linarith
  have hvt : ∀ i, v i = (γ (Circle.exp (2 * π * t i)) : ExtPlane) := by
    intro i
    rw [hv i]
    change (A (Complex.exp (s i * I)) : ExtPlane) =
      (A ((Circle.exp (s 0) * Circle.exp (2 * π * t i) : Circle) : ℂ) : ExtPlane)
    rw [← Circle.exp_add]
    have htangle : s 0 + 2 * π * t i = s i := by
      dsimp [t]
      nlinarith [div_mul_cancel₀ (s i - s 0) hπ.ne']
    rw [htangle, Circle.coe_exp]
  let β : ℝ → ℂ := fun u => (rot (Circle.exp (2 * π * u)) : ℂ)
  have hβc : Continuous β := by unfold β; fun_prop
  have hβn : ∀ u ∈ Icc (0 : ℝ) 1, ‖β u‖ = 1 := fun _ _ => Circle.norm_coe _
  have hβD : MapsTo β (Icc (0 : ℝ) 1) (closedBall 0 1) :=
    fun u _hu => hcircle (rot (Circle.exp (2 * π * u)))
  have hβper : β 1 = β 0 := by
    have hE : Circle.exp (2 * π) = Circle.exp 0 := by
      rw [Circle.exp_eq_exp]
      exact ⟨1, by push_cast; ring⟩
    simpa only [β, mul_one, mul_zero] using congrArg (fun z => (rot z : ℂ)) hE
  let L : ℝ → ℂ := fun u => ((s 0 + 2 * π * u : ℝ) : ℂ) * I
  have hLc : Continuous L := by unfold L; fun_prop
  have hLe : ∀ u ∈ Icc (0 : ℝ) 1, Complex.exp (L u) = β u := by
    intro u _hu
    change Complex.exp (((s 0 + 2 * π * u : ℝ) : ℂ) * I) =
      ((Circle.exp (s 0) * Circle.exp (2 * π * u) : Circle) : ℂ)
    rw [Circle.coe_mul, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  obtain ⟨M, hMc, hMe⟩ := exists_continuousOn_log_lift
    (hAc.comp hβc.continuousOn hβD) (fun u hu heq => by
      have hz := hAi (hβD hu) (mem_closedBall_self zero_le_one) heq
      have hn := congrArg norm hz
      rw [hβn u hu, norm_zero] at hn
      exact one_ne_zero hn)
  have hMturn : M 1 - M 0 = 2 * π * I := by
    rw [conformalClosedDisc_logIncrement hAc hAi hA.1 hβc.continuousOn hβper hβn
      hLc.continuousOn hMc hLe hMe]
    dsimp [L]
    push_cast
    ring
  exact ⟨γ, hγc, hγi, hγrange, t, ht, htmem, hvt,
    A 0, hA.mapsTo (mem_ball_self zero_lt_one), M, hMc, hMe, hMturn⟩

end LowDimensionalTopology.Geometry.Quasiconformal
