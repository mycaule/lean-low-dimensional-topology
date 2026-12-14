/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.PositiveAnnularCoordinateCharts
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNThreeBlockData
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.MonotoneCoordinateWinding
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Positivity in the literal radial annulus coordinates

Local inverse sheets of the actual complex exponential convert the radial
annulus coordinates into transverse-angular coordinates. The intervening
real coordinate change is increasing, so positive local winding is retained.
The actual closed annular embedding supplies global continuity and
injectivity on each target-chart domain.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Auxiliary.Analysis

private def radialLogCoordinates (z : ℂ) : ℂ :=
  ((Real.exp z.re - 1 : ℝ) : ℂ) + (z.im : ℂ) * Complex.I

private theorem radialLogCoordinates_re (z : ℂ) :
    (radialLogCoordinates z).re = Real.exp z.re - 1 := by
  simp only [radialLogCoordinates, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

private theorem radialLogCoordinates_im (z : ℂ) : (radialLogCoordinates z).im = z.im := by
  simp only [radialLogCoordinates, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]

private theorem radialLogCoordinates_continuous : Continuous radialLogCoordinates := by
  unfold radialLogCoordinates
  fun_prop

private theorem radialLogCoordinates_injective : Function.Injective radialLogCoordinates := by
  intro z w he
  apply Complex.ext
  · have hr := congrArg Complex.re he
    simp only [radialLogCoordinates, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      zero_mul, sub_zero, add_zero] at hr
    exact Real.exp_injective (by linarith)
  · simpa [radialLogCoordinates] using congrArg Complex.im he

private theorem radialLogCoordinates_positiveLocalWinding (z : ℂ) :
    HasPositiveLocalWindingAt radialLogCoordinates z := by
  have hw := monotone_coordinates_positiveLocalWinding (fun r : ℝ => Real.exp r - 1) id
    (Real.continuous_exp.sub continuous_const) continuous_id
    (fun _ _ h => sub_lt_sub_right (Real.exp_lt_exp.mpr h) 1) (fun _ _ h => h) z
  convert hw using 1
  ext w
  apply Complex.ext
  · exact radialLogCoordinates_re w
  · exact radialLogCoordinates_im w

private theorem exp_positiveLocalWinding (z : ℂ) : HasPositiveLocalWindingAt Complex.exp z := by
  have hw : HasPositiveLocalWindingAt (id : ℂ → ℂ) z := by
    convert monotone_coordinates_positiveLocalWinding id id continuous_id continuous_id
      (fun _ _ h => h) (fun _ _ h => h) z using 1
    ext w
    exact Complex.ext rfl rfl
  simpa only [Function.comp_id] using hw.postcomp_holomorphic isOpen_univ (mem_univ z)
    continuous_id.continuousOn Function.injective_id.injOn isOpen_univ (mem_univ z)
    Complex.differentiable_exp.differentiableOn (by simp [Complex.exp_ne_zero])

private theorem circle_exp_arg_exp (z : ℂ) :
    Circle.exp (Complex.arg (Complex.exp z)) = Circle.exp z.im := by
  have he : Complex.exp z = (Real.exp z.re : ℂ) * (Circle.exp z.im : ℂ) := by
    calc
      Complex.exp z = Complex.exp ((z.re : ℂ) + (z.im : ℂ) * Complex.I) :=
        congrArg Complex.exp (Complex.re_add_im z).symm
      _ = _ := by rw [Complex.exp_add, ← Complex.ofReal_exp]; rfl
  rw [he, Complex.arg_real_mul _ (Real.exp_pos _)]
  exact Circle.exp_arg (Circle.exp z.im)

private theorem originalFNAnnulusPlane_exp
    {X : Type} (e : Circle × I → X) (z : ℂ) :
    originalFNAnnulusPlane e (Complex.exp z) =
      originalAnnularCoordinatePlane e (radialLogCoordinates z) := by
  simp only [originalFNAnnulusPlane, originalAnnularCoordinatePlane,
    circle_exp_arg_exp, radialLogCoordinates_re, radialLogCoordinates_im, Complex.norm_exp]

private theorem circle_exp_arg_coe (z : ℂ) (hz : z ≠ 0) :
    (Circle.exp (Complex.arg z) : ℂ) = z / (‖z‖ : ℂ) := by
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))).mpr
  rw [mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

private theorem circle_exp_arg_continuousOn :
    ContinuousOn (fun z : ℂ => Circle.exp (Complex.arg z)) {z : ℂ | z ≠ 0} := by
  have hi : Topology.IsEmbedding ((↑) : Circle → ℂ) := Topology.IsEmbedding.subtypeVal
  apply hi.continuousOn_iff.mpr
  apply ContinuousOn.congr
    (continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
      (fun z hz => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)))
  intro z hz
  exact circle_exp_arg_coe z hz

private theorem originalFNAnnulusPlane_continuous_injective
    {X : Type} [TopologicalSpace X] (e : Circle × I → X)
    (he : Topology.IsClosedEmbedding e) :
    ContinuousOn (originalFNAnnulusPlane e) {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2} ∧
      InjOn (originalFNAnnulusPlane e) {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2} := by
  have hnonzero : {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2} ⊆ {z : ℂ | z ≠ 0} := by
    intro z hz heq
    have hnorm : 1 < ‖z‖ := hz.1
    rw [heq, norm_zero] at hnorm
    linarith
  constructor
  · exact he.continuous.comp_continuousOn
      ((circle_exp_arg_continuousOn.mono hnonzero).prodMk
        ((continuous_projIcc.comp (continuous_norm.sub continuous_const)).continuousOn))
  · intro z hz w hw heq
    have hpair := he.isEmbedding.injective heq
    have hangle := congrArg Prod.fst hpair
    change Circle.exp (Complex.arg z) = Circle.exp (Complex.arg w) at hangle
    have hradial := congrArg (fun p : Circle × I => (p.2 : ℝ)) hpair
    simp only [Set.projIcc_of_mem zero_le_one
      (show ‖z‖ - 1 ∈ Icc (0 : ℝ) 1 by constructor <;> linarith [hz.1, hz.2]),
      Set.projIcc_of_mem zero_le_one
        (show ‖w‖ - 1 ∈ Icc (0 : ℝ) 1 by constructor <;> linarith [hw.1, hw.2])] at hradial
    have hnorm : ‖z‖ = ‖w‖ := by linarith
    calc
      z = (‖z‖ : ℂ) * (Circle.exp (Complex.arg z) : ℂ) :=
        (Complex.norm_mul_exp_arg_mul_I z).symm
      _ = (‖w‖ : ℂ) * (Circle.exp (Complex.arg w) : ℂ) := by rw [hnorm, hangle]
      _ = w := Complex.norm_mul_exp_arg_mul_I w

private theorem exists_exp_local_sheet (z : ℂ) :
    ∃ E : OpenPartialHomeomorph ℂ ℂ, z ∈ E.source ∧ ∀ w : ℂ, E w = Complex.exp w := by
  let hf := (Complex.hasStrictDerivAt_exp z).hasStrictFDerivAt_equiv (Complex.exp_ne_zero z)
  let E := hf.toOpenPartialHomeomorph Complex.exp
  exact ⟨E, hf.mem_toOpenPartialHomeomorph_source,
    fun w => congrFun hf.toOpenPartialHomeomorph_coe w⟩

/-- Positive transverse-angular coordinates of an actual closed annulus
are positive in the literal radial annulus coordinates used by the original
Fenchel--Nielsen three-block data. -/
theorem originalFNPositiveAnnulus_of_positiveChart
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (e : Circle × I → X) (hemb : Topology.IsClosedEmbedding e)
    (he : IsOriginalPositiveAnnularChart R e) : OriginalFNPositiveAnnulus R e := by
  obtain ⟨hcont, hinj⟩ := originalFNAnnulusPlane_continuous_injective e hemb
  have hA : IsOpen {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  intro χ hχ
  let F : ℂ → ℂ := fun z => χ (originalFNAnnulusPlane e z)
  let D := {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2} ∩ originalFNAnnulusPlane e ⁻¹' χ.source
  have hD : IsOpen D := hcont.isOpen_inter_preimage hA χ.open_source
  have hFc : ContinuousOn F D := χ.continuousOn.comp (hcont.mono inter_subset_left)
    (fun _ hz => hz.2)
  have hFi : InjOn F D := by
    intro z hz w hw heq
    exact hinj hz.1 hw.1 (χ.injOn hz.2 hw.2 heq)
  apply isSensePreserving_of_positiveLocalWinding hD hFc hFi
  intro z hz
  have hz0 : z ≠ 0 := by
    intro heq
    have hnorm : 1 < ‖z‖ := hz.1.1
    rw [heq, norm_zero] at hnorm
    linarith
  let ζ := Complex.log z
  obtain ⟨E, hζ, hE⟩ := exists_exp_local_sheet ζ
  have hEz : E ζ = z := (hE ζ).trans (Complex.exp_log hz0)
  have hzE : z ∈ E.target := hEz ▸ E.map_source hζ
  have hinv : E.symm z = ζ := by rw [← hEz, E.left_inv hζ]
  have hwE : HasPositiveLocalWindingAt E ζ := by
    simpa only [show (E : ℂ → ℂ) = Complex.exp from funext hE] using exp_positiveLocalWinding ζ
  have hwEi : HasPositiveLocalWindingAt E.symm z := by
    simpa only [hEz] using hwE.localInverse hζ
  let T : ℂ → ℂ := radialLogCoordinates ∘ E.symm
  have hTc : ContinuousOn T E.target :=
    radialLogCoordinates_continuous.comp_continuousOn E.symm.continuousOn
  have hTi : InjOn T E.target := by
    intro u hu v hv huv
    exact E.symm.injOn hu hv (radialLogCoordinates_injective huv)
  have hwT : HasPositiveLocalWindingAt T z :=
    hwEi.comp (radialLogCoordinates_positiveLocalWinding (E.symm z)) E.open_target hzE
      E.symm.continuousOn E.symm.injOn isOpen_univ (mem_univ _)
      radialLogCoordinates_continuous.continuousOn radialLogCoordinates_injective.injOn
  have hcoord : EqOn (fun w => originalAnnularCoordinatePlane e (T w))
      (originalFNAnnulusPlane e) E.target := by
    intro w hw
    have hback : Complex.exp (E.symm w) = w := (hE _).symm.trans (E.right_inv hw)
    exact (originalFNAnnulusPlane_exp e (E.symm w)).symm.trans
      (congrArg (originalFNAnnulusPlane e) hback)
  let a := Complex.arg z
  let P := originalAnnularCoordinateChart e hemb a χ
  have hTre : (T z).re = ‖z‖ - 1 := by
    dsimp only [T, Function.comp_apply]
    rw [hinv]
    rw [radialLogCoordinates_re, Complex.log_re, Real.exp_log (norm_pos_iff.mpr hz0)]
  have hTim : (T z).im = a := by
    dsimp only [T, Function.comp_apply]
    rw [hinv]
    rw [radialLogCoordinates_im]
    exact Complex.log_im z
  have hzP : T z ∈ P.source := by
    change T z ∈ originalAnnularCoordinateDomain a ∩ originalAnnularCoordinatePlane e ⁻¹' χ.source
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hTre]
      linarith [hz.1.1]
    · rw [hTre]
      linarith [hz.1.2]
    · rw [hTim]
      exact isLocalHomeomorph_circleExp.self_mem_localInverseAt_target
    · change originalAnnularCoordinatePlane e (T z) ∈ χ.source
      rw [show originalAnnularCoordinatePlane e (T z) = originalFNAnnulusPlane e z from hcoord hzE]
      exact hz.2
  have hwP := originalAnnularCoordinateChart_positiveLocalWinding R e hemb he a χ hχ (T z) hzP
  have hpost := hwT.comp hwP E.open_target hzE hTc hTi
    P.open_source hzP P.continuousOn P.injOn
  apply hpost.congr_on E.open_target hzE
  intro w hw
  change χ (originalAnnularCoordinatePlane e (T w)) = χ (originalFNAnnulusPlane e w)
  exact congrArg χ (hcoord hw)

end LowDimensionalTopology.Geometry.Teichmuller
