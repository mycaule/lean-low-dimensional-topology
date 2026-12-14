/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCompactSupport

/-! The actual inward half correction fixes every source point outside
a genuine compact support. The inward side is derived for each intrinsic
pants, rather than supplied as an extra structural certificate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- The literal closed angular band is contained in the compact-support
slope band, with the original canonical half-width coefficient. -/
theorem closedAngularBand_subset_closedCanonicalSlopeBand (s : ℝ) (hs : 0 < s) :
    closedAngularBand (canonicalBandWidth s hs) ⊆ closedCanonicalSlopeBand s := by
  intro z hz
  let θ := canonicalBandWidth s hs
  have hi : verticalInclination 0 z ≤ (θ : ℝ) := by
    rw [verticalInclination_zero_eq_arg]
    exact (mem_closedAngularBand_iff θ z).mp hz
  have himem := verticalInclination_mem_Ico 0 z
  have htan : Real.tan (verticalInclination 0 z) ≤ Real.tan (θ : ℝ) :=
    Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [Real.pi_pos, himem.1], himem.2⟩
      ⟨by linarith [Real.pi_pos, θ.property.1], θ.property.2⟩ hi
  have hr : |z.re| / z.im ≤ Real.tan (θ : ℝ) := by
    rw [← verticalLine_pointDist_sinh_inclination] at htan
    simpa only [verticalLine_pointDist_sinh, sub_zero] using htan
  have hc := (div_le_iff₀ z.im_pos).mp hr
  have hsinh : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
  have ht := tan_canonicalBandWidth_mul_sinh s hs
  change |Real.sinh s * z.re| ≤ z.im / 2
  rw [abs_mul, abs_of_pos hsinh]
  have hm := mul_le_mul_of_nonneg_left hc hsinh.le
  dsimp only [θ] at hm
  calc
    Real.sinh s * |z.re| ≤ Real.sinh s * (Real.tan (canonicalBandWidth s hs : ℝ) * z.im) := hm
    _ = (Real.tan (canonicalBandWidth s hs : ℝ) * Real.sinh s) * z.im := by ring
    _ = z.im / 2 := by rw [ht]; ring

set_option backward.isDefEq.respectTransparency false in
/-- On its actual inward closed half-plane, the correction is the
identity off the genuine smaller compact-support band. -/
theorem bookAngularHalfCollarCorrection_eq_self_off_support
    (s : ℝ) (hs : 0 < s) (t : ℝ) (c : Fin 2) (z : ℍ)
    (hside : if c = 0 then z.re ≤ 0 else 0 ≤ z.re)
    (hz : z ∉ closedCanonicalSlopeBand s) :
    bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t 0 c z = z := by
  classical
  let θ := canonicalBandWidth s hs
  have hband : z ∉ closedAngularBand θ :=
    fun h => hz (closedAngularBand_subset_closedCanonicalSlopeBand s hs h)
  by_cases hc : c = 0
  · rw [ite_eq_left hc] at hside
    have hlo : Real.pi / 2 ≤ Complex.arg (z : ℂ) := by
      by_contra h
      rcases Complex.arg_lt_pi_div_two_iff.mp (lt_of_not_ge h) with hr | hi | he
      · exact (not_lt_of_ge hside) hr
      · exact (not_lt_of_ge z.im_pos.le) hi
      · exact z.ne_zero he
    have hhi : Real.pi / 2 + (θ : ℝ) < Complex.arg (z : ℂ) := by
      by_contra h
      apply hband
      exact ⟨by linarith [θ.property.1], le_of_not_gt h⟩
    simp only [bookAngularHalfCollarCorrection, ite_eq_left hc]
    exact leftAngularHalfCollarCorrection_eq_self θ t z hhi
  · rw [ite_eq_right hc] at hside
    have hhi : Complex.arg (z : ℂ) ≤ Real.pi / 2 :=
      Complex.arg_le_pi_div_two_iff.mpr (Or.inl hside)
    have hlo : Complex.arg (z : ℂ) < Real.pi / 2 - (θ : ℝ) := by
      by_contra h
      apply hband
      exact ⟨le_of_not_gt h, by linarith [θ.property.1]⟩
    simp only [bookAngularHalfCollarCorrection, ite_eq_right hc]
    exact rightAngularHalfCollarCorrection_eq_self θ t z hlo

set_option backward.isDefEq.respectTransparency false in
/-- The actual intrinsic kernel determines a physical side which also
contains its entire completed preimage. -/
theorem OriginalFNIntrinsicPants.exists_normalized_closed_kernel_side
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}
    (D : OriginalFNIntrinsicPants M C global) (i : Fin 3)
    {Γ : Subgroup Deck}
    (hp : let := D.riemannSurface.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ D.model.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers D.model.halfPlaneCover A (D.cuff i).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    let pQ := LiZhongQC.adjustProjection D.model.halfPlaneCover Q
    ∃ c : Fin 2,
      (∀ z, pQ z ∈ D.kernel → if c = 0 then z.re < 0 else 0 < z.re) ∧
      ∀ z, pQ z ∈ closure D.kernel → if c = 0 then z.re ≤ 0 else 0 ≤ z.re := by
  let := D.riemannSurface.toRiemannAtlas.toChartedSpace
  let pQ := LiZhongQC.adjustProjection D.model.halfPlaneCover Q
  have hcl : pQ ⁻¹' closure D.kernel = closure (pQ ⁻¹' D.kernel) :=
    (LiZhongQC.adjustProjection_isUniformization hp Q).1.isLocalHomeomorph.isOpenMap
      |>.preimage_closure_eq_closure_preimage (LiZhongQC.adjustProjection_isUniformization hp Q).1.continuous _
  rcases OriginalFNIntrinsicPants.normalized_kernel_side_cases D i hp A Q s hs hAΓ hcov hQA with hn | hp'
  · refine ⟨0, ?_, ?_⟩
    · intro z hz
      exact hn z hz
    · have hsub : closure (pQ ⁻¹' D.kernel) ⊆ {z : ℍ | z.re ≤ 0} :=
        closure_minimal (fun z hz => (hn z hz).le)
          (isClosed_le UpperHalfPlane.continuous_re continuous_const)
      intro z hz
      exact hsub (hcl ▸ hz)
  · refine ⟨1, ?_, ?_⟩
    · intro z hz
      exact hp' z hz
    · have hsub : closure (pQ ⁻¹' D.kernel) ⊆ {z : ℍ | 0 ≤ z.re} :=
        closure_minimal (fun z hz => (hp' z hz).le)
          (isClosed_le continuous_const UpperHalfPlane.continuous_re)
      intro z hz
      exact hsub (hcl ▸ hz)

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
