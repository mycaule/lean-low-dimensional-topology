/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularIntrinsicCollar
public import LowDimensionalTopology.Geometry.Fuchsian.Ford.FordOrdinaryOrbits

/-! A genuine compact projected support for elementary angular correction.
The full prescribed cyclic period supplies representatives in one closed
height slab; no properness of the universal covering is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- A closed slope band containing the literal angular support, strictly
inside the prescribed canonical strip. -/
def closedCanonicalSlopeBand (s : ℝ) : Set ℍ :=
  {z | |Real.sinh s * z.re| ≤ z.im / 2}

set_option backward.isDefEq.respectTransparency false in
/-- This support is actually closed in the original half-plane topology. -/
theorem closedCanonicalSlopeBand_isClosed (s : ℝ) : IsClosed (closedCanonicalSlopeBand s) :=
  isClosed_le ((continuous_const.mul UpperHalfPlane.continuous_re).abs)
    (UpperHalfPlane.continuous_im.div_const 2)

set_option backward.isDefEq.respectTransparency false in
/-- The strict margin is supplied by the actual positive imaginary part. -/
theorem closedCanonicalSlopeBand_subset_strip (s : ℝ) :
    closedCanonicalSlopeBand s ⊆ hCanonicalRegion (hLogDilationSL s) := by
  intro z hz
  rw [hCanonicalRegion_logDilation]
  change |Real.sinh s * z.re| < z.im
  exact hz.trans_lt (by linarith [z.im_pos])

set_option backward.isDefEq.respectTransparency false in
/-- Every positive radial scaling preserves this same closed support. -/
theorem positive_radial_mem_slopeBand_iff
    (s : ℝ) (a : {r : ℝ // 0 < r}) (z : ℍ) :
    a • z ∈ closedCanonicalSlopeBand s ↔ z ∈ closedCanonicalSlopeBand s := by
  have hre : (a • z).re = (a : ℝ) * z.re := by
    rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      UpperHalfPlane.coe_re]
  have him : (a • z).im = (a : ℝ) * z.im := by
    rw [← UpperHalfPlane.coe_im, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      UpperHalfPlane.coe_im]
  change |Real.sinh s * (a • z).re| ≤ (a • z).im / 2 ↔
    |Real.sinh s * z.re| ≤ z.im / 2
  rw [hre, him, show Real.sinh s * ((a : ℝ) * z.re) = (a : ℝ) * (Real.sinh s * z.re) by ring,
    abs_mul, abs_of_pos a.property, mul_div_assoc]
  exact mul_le_mul_iff_right₀ a.property

set_option backward.isDefEq.respectTransparency false in
/-- Actual full-period powers put every support point in a closed
fundamental height slab, preserving the same original projection. -/
theorem originalCuff_slopeBand_height_representative
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (z : ℍ) (hz : z ∈ closedCanonicalSlopeBand s) :
    ∃ w : ℍ, w ∈ closedCanonicalSlopeBand s ∧ 1 ≤ w.im ∧ w.im ≤ Real.exp (2 * s) ∧
      LiZhongQC.adjustProjection M.halfPlaneCover Q w =
        LiZhongQC.adjustProjection M.halfPlaneCover Q z := by
  let v := Real.log z.im / (2 * s)
  let n : ℤ := -Int.floor v
  let a : {r : ℝ // 0 < r} := ⟨Real.exp (2 * ((n : ℝ) * s)), Real.exp_pos _⟩
  let w := a • z
  have hlog : 0 ≤ 2 * ((n : ℝ) * s) + Real.log z.im ∧
      2 * ((n : ℝ) * s) + Real.log z.im ≤ 2 * s := by
    have h0 := Int.floor_le v
    have h1 := Int.lt_floor_add_one v
    have hv : v * (2 * s) = Real.log z.im := div_mul_cancel₀ _ (by linarith)
    have hn : (n : ℝ) = -(Int.floor v : ℝ) := Int.cast_neg _
    rw [hn]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h0) (show 0 ≤ 2 * s by linarith),
      mul_pos (sub_pos.mpr h1) (show 0 < 2 * s by linarith)]
  have him : w.im = Real.exp (2 * ((n : ℝ) * s) + Real.log z.im) := by
    change (a • z).im = _
    rw [← UpperHalfPlane.coe_im, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      UpperHalfPlane.coe_im]
    change Real.exp (2 * ((n : ℝ) * s)) * z.im = _
    rw [Real.exp_add, Real.exp_log z.im_pos]
  have hw : w ∈ closedCanonicalSlopeBand s := (positive_radial_mem_slopeBand_iff s a z).mpr hz
  refine ⟨w, hw, ?_, ?_, ?_⟩
  · rw [him]
    exact Real.one_le_exp_iff.mpr hlog.1
  · rw [him]
    exact Real.exp_le_exp.mpr hlog.2
  · have he : w = hLogDilationSL ((n : ℝ) * s) • z := by
      apply UpperHalfPlane.ext
      rw [hLogDilationSL_coe]
      change ((a • z : ℍ) : ℂ) = _
      rw [UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
    exact ((originalCuff_normalized_canonical_fibers q hq hp A Q s hs hAΓ hcov hQA
      z (closedCanonicalSlopeBand_subset_strip s hz) w (closedCanonicalSlopeBand_subset_strip s hw)).mpr
      ⟨n, he⟩).symm

set_option backward.isDefEq.respectTransparency false in
/-- The actual projected angular support is compact, even on a noncompact
intrinsic extension, because only one full-period height slab is needed. -/
theorem originalCuff_projected_slopeBand_isCompact
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    IsCompact (LiZhongQC.adjustProjection M.halfPlaneCover Q '' closedCanonicalSlopeBand s) := by
  let := R.toRiemannAtlas.toChartedSpace
  let B := closedCanonicalSlopeBand s ∩ {z : ℍ | 1 ≤ z.im ∧ z.im ≤ Real.exp (2 * s)}
  have hBclosed : IsClosed B := (closedCanonicalSlopeBand_isClosed s).inter
    ((isClosed_le continuous_const UpperHalfPlane.continuous_im).inter
      (isClosed_le UpperHalfPlane.continuous_im continuous_const))
  let k := 1 / (2 * Real.sinh s)
  have hk : 0 < k := one_div_pos.mpr (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr hs))
  have hBcompact : IsCompact B := by
    apply (halfPlane_norm_slab_isCompact ((k + 1) * Real.exp (2 * s)) 1 zero_lt_one).of_isClosed_subset hBclosed
    intro z hz
    have hsinh : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
    have hratio : |z.re| ≤ k * z.im := by
      have hb := hz.1
      change |Real.sinh s * z.re| ≤ z.im / 2 at hb
      rw [abs_mul, abs_of_pos hsinh] at hb
      dsimp only [k]
      calc
        |z.re| ≤ z.im / (2 * Real.sinh s) :=
          (le_div_iff₀ (show 0 < 2 * Real.sinh s by positivity)).mpr (by nlinarith)
        _ = 1 / (2 * Real.sinh s) * z.im := by ring
    refine ⟨?_, hz.2.1⟩
    calc
      ‖(z : ℂ)‖ ≤ |z.re| + z.im := by
        simpa only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, abs_of_pos z.im_pos] using
          Complex.norm_le_abs_re_add_abs_im (z : ℂ)
      _ ≤ (k + 1) * z.im := by nlinarith
      _ ≤ (k + 1) * Real.exp (2 * s) := mul_le_mul_of_nonneg_left hz.2.2 (by linarith)
  have he : LiZhongQC.adjustProjection M.halfPlaneCover Q '' closedCanonicalSlopeBand s =
      LiZhongQC.adjustProjection M.halfPlaneCover Q '' B := by
    apply subset_antisymm
    · rintro y ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hw0, hw1, hproj⟩ := originalCuff_slopeBand_height_representative
        q hq hp A Q s hs hAΓ hcov hQA z hz
      exact ⟨w, ⟨hw, hw0, hw1⟩, hproj⟩
    · exact image_mono inter_subset_left
  rw [he]
  exact hBcompact.image (LiZhongQC.adjustProjection_isUniformization hp Q).1.continuous

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
