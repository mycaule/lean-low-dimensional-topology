/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.LocalWindingSign
public import LowDimensionalTopology.External.TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Winding one or minus one for an actual plane embedding

The radial degree theorem is the imported result from
google-deepmind/formal-papers, `PaperLib/Topology/SurfaceMappingClass/BigonPush.lean`.
It applies to the actual image of a source circle, whose bounded inside is
identified using invariance of domain.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Metric Topology
open scoped Real

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis
open LiZhongQC

private theorem circle_exp_im_normalize (z : ℂ) :
    (Circle.exp z.im : ℂ) = Complex.exp z / (‖Complex.exp z‖ : ℂ) := by
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
    (Complex.exp_ne_zero z)))).mpr
  rw [Circle.coe_exp, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  exact (add_comm _ _).trans (Complex.re_add_im z)

private def radialCircleMap (γ : Circle → ℂ) (hc : Continuous γ)
    (hne : ∀ z, γ z ≠ 0) : C(Circle, Circle) :=
  ⟨fun z => ⟨γ z / (‖γ z‖ : ℂ),
      TopologicalSpace.norm_div_norm_mem_unitSphere (hne z)⟩,
    (hc.div (Complex.continuous_ofReal.comp hc.norm)
      (fun z => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne z)))).subtype_mk _⟩

private theorem logarithm_change_eq_circleDegree
    (γ : Circle → ℂ) (hc : Continuous γ) (hne : ∀ z, γ z ≠ 0)
    (L : ℝ → ℂ) (hL : ContinuousOn L (Icc 0 1))
    (hLe : ∀ t ∈ Icc (0 : ℝ) 1,
      Complex.exp (L t) = γ (Circle.exp (2 * π * t))) :
    L 1 - L 0 = (radialCircleMap γ hc hne).circleDegree * (2 * π * I) := by
  let f := radialCircleMap γ hc hne
  have hθ : Continuous (fun t : unitInterval => (L t).im) :=
    Complex.continuous_im.comp (hL.comp_continuous continuous_subtype_val (fun t => t.property))
  have hθe (t : unitInterval) : Circle.exp (L t).im = (Circle.expLoop.map f.continuous) t := by
    apply Circle.coe_injective
    rw [circle_exp_im_normalize, hLe t t.property]
    rw [Path.map_coe, Function.comp_apply, Circle.expLoop_apply]
    rfl
  have him := Circle.sub_eq_degree_mul (Circle.expLoop.map f.continuous) hθ hθe
  rw [← ContinuousMap.circleDegree_def] at him
  change (L 1).im - (L 0).im = (f.circleDegree : ℝ) * (2 * π) at him
  have hper : Complex.exp (L 1) = Complex.exp (L 0) := by
    rw [hLe 1 (by simp), hLe 0 (by simp)]
    simp
  have hre : (L 1).re = (L 0).re :=
    Real.exp_injective (by simpa only [Complex.norm_exp] using congrArg norm hper)
  have hconst : (2 * π * I : ℂ) = ((2 * π : ℝ) : ℂ) * I := by push_cast; rfl
  rw [hconst]
  apply Complex.ext
  · simp only [Complex.sub_re, hre, sub_self, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul]
  · change (L 1).im - (L 0).im = _
    simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, mul_one]
    exact him

private theorem image_ball_eq_jordanInside
    {f : ℂ → ℂ} {U : Set ℂ} (_hU : IsOpen U) (hc : ContinuousOn f U) (hi : InjOn f U)
    (p : ℂ) {r : ℝ} (hr : 0 < r) (hsub : closedBall p r ⊆ U) :
    f '' ball p r = TauCeti.jordanInside (f '' sphere p r) := by
  have hbc : ContinuousOn f (closedBall p r) := hc.mono hsub
  have hbi : InjOn f (closedBall p r) := hi.mono hsub
  have hbo : IsOpen (f '' ball p r) :=
    isOpen_image_of_continuousOn_injOn isOpen_ball
      (hbc.mono ball_subset_closedBall) (hbi.mono ball_subset_closedBall)
  have hcompact : IsCompact (f '' closedBall p r) :=
    (isCompact_closedBall p r).image_of_continuousOn hbc
  have hcl : closure (f '' ball p r) = f '' closedBall p r := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono ball_subset_closedBall) hcompact.isClosed
    · have hcc : closure (ball p r) = closedBall p r := closure_ball p hr.ne'
      rw [← hcc]
      exact (hcc.symm ▸ hbc).image_closure
  have hfr : frontier (f '' ball p r) = f '' sphere p r := by
    rw [hbo.frontier_eq, hcl, ← hbi.image_sdiff_subset ball_subset_closedBall,
      closedBall_sdiff_ball]
  have hJ : TauCeti.IsJordanCurve (f '' sphere p r) :=
    (TauCeti.isJordanCurve_sphere p hr).image
      (hbc.mono sphere_subset_closedBall) (hbi.mono sphere_subset_closedBall)
  have hJfr : TauCeti.IsJordanCurve (frontier (f '' ball p r)) := hfr.symm ▸ hJ
  have heq := hJfr.eq_filledHull_sdiff_of_isOpen_of_isBounded hbo
    (hcompact.isBounded.subset (image_mono ball_subset_closedBall))
  simpa only [hfr, TauCeti.jordanInside_def] using heq

private theorem embedding_circle_winding_eq_one_or_neg_one
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hc : ContinuousOn f U) (hi : InjOn f U)
    (p : ℂ) {r : ℝ} (hr : 0 < r) (hsub : closedBall p r ⊆ U) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧
      ∀ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) →
        (∀ t ∈ Icc (0 : ℝ) 1,
          Complex.exp (L t) = f (p + r * Complex.exp (2 * π * I * t)) - f p) →
        L 1 - L 0 = d * (2 * π * I) := by
  let g : ℂ → ℂ := fun z => f z - f p
  have hgc : ContinuousOn g U := hc.sub continuousOn_const
  have hgi : InjOn g U := by
    intro z hz w hw h
    apply hi hz hw
    exact sub_left_inj.mp h
  have hpU : p ∈ U := hsub (mem_closedBall_self hr.le)
  have hparam (z : Circle) : p + (r : ℂ) * (z : ℂ) ∈ sphere p r := by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  let γ : Circle → ℂ := fun z => g (p + (r : ℂ) * (z : ℂ))
  have hγc : Continuous γ := hgc.comp_continuous
    (continuous_const.add (continuous_const.mul continuous_subtype_val))
    (fun z => hsub (sphere_subset_closedBall (hparam z)))
  have hγi : Function.Injective γ := by
    intro z w he
    have hzw := hgi (hsub (sphere_subset_closedBall (hparam z)))
      (hsub (sphere_subset_closedBall (hparam w))) he
    exact Circle.coe_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne')
      (add_left_cancel hzw))
  have hrange : range γ = g '' sphere p r := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, hparam z, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨TauCeti.sphereCircleHomeomorph p hr ⟨z, hz⟩, ?_⟩
      change g (p + (r : ℂ) * (TauCeti.sphereCircleHomeomorph p hr ⟨z, hz⟩ : ℂ)) = g z
      rw [TauCeti.coe_sphereCircleHomeomorph_apply]
      congr 1
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
      ring
  have hzero : (0 : ℂ) ∈ TauCeti.jordanInside (range γ) := by
    rw [hrange, ← image_ball_eq_jordanInside hU hgc hgi p hr hsub]
    exact ⟨p, mem_ball_self hr, sub_self _⟩
  let φ : Circle ≃ₜ range γ := (hγc.isClosedEmbedding hγi).isEmbedding.toHomeomorph
  have hJ : TauCeti.IsJordanCurve (range γ) := TauCeti.isJordanCurve_iff.mpr ⟨φ.symm⟩
  have hne (z : Circle) : γ z ≠ 0 := by
    intro he
    exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self (range γ)) hzero
      (he ▸ mem_range_self z)
  let F := radialCircleMap γ hγc hne
  have hsign : F.circleDegree = 1 ∨ F.circleDegree = -1 :=
    TopologicalSpace.circleDegree_eq_one_or_neg_one_of_isJordanCurve_zero_mem_inside hJ hzero φ
  refine ⟨F.circleDegree, hsign, ?_⟩
  intro L hL hLe
  apply logarithm_change_eq_circleDegree γ hγc hne L hL
  intro t ht
  have he : (((2 * π * t : ℝ) : ℂ) * I) = 2 * π * I * t := by push_cast; ring
  simpa only [γ, g, Circle.coe_exp, he] using hLe t ht

set_option maxHeartbeats 800000 in
/-- Every actual local plane embedding has winding sign one or minus one.
Neither a differentiability assumption nor an orientation premise is needed. -/
theorem exists_localWindingSign_of_embedding
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn f U) (hi : InjOn f U) {p : ℂ} (hp : p ∈ U) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ HasLocalWindingAt f p d := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU p hp
  let R := ε / 2
  have hR : 0 < R := half_pos hε
  have hsub : closedBall p R ⊆ U :=
    (closedBall_subset_ball (half_lt_self hε)).trans hεU
  obtain ⟨d, hd, hwind⟩ := embedding_circle_winding_eq_one_or_neg_one hU hc hi p hR hsub
  refine ⟨d, hd, R, hR, ?_⟩
  intro ρ hρ hρR L hL hLe
  let radius : ℝ → ℝ := fun s => (1 - s) * R + s * ρ
  have hradius (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      0 < radius s ∧ radius s ≤ R := by
    have hprod := mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hρR.le)
    have hprod' := mul_nonneg hs.1 (sub_nonneg.mpr hρR.le)
    dsimp only [radius]
    constructor <;> nlinarith
  let H : ℝ → ℝ → ℂ := fun s t =>
    f (p + radius s * Complex.exp (2 * π * I * t)) - f p
  have hcircleU (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
      p + radius s * Complex.exp (2 * π * I * t) ∈ U := by
    apply hsub
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_exp]
    simpa [abs_of_pos (hradius s hs).1] using (hradius s hs).2
  have hmap : ContinuousOn
      (fun st : ℝ × ℝ => f (p + radius st.1 * Complex.exp (2 * π * I * st.2)))
      (Icc 0 1 ×ˢ Icc 0 1) :=
    hc.comp (by dsimp [radius]; fun_prop) (fun st hst => hcircleU st.1 hst.1 st.2)
  have hHc : ContinuousOn (Function.uncurry H) (Icc 0 1 ×ˢ Icc 0 1) :=
    hmap.sub continuousOn_const
  have hHne (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
      (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) : H s t ≠ 0 := by
    intro he
    have heq := hi (hcircleU s hs t) hp (sub_eq_zero.mp he)
    have hn := congrArg (fun z : ℂ => ‖z - p‖) heq
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_exp] at hn
    have hrad := (hradius s hs).1
    simp [abs_of_pos hrad] at hn
    linarith
  have hHper (s : ℝ) : H s 1 = H s 0 := by simp [H]
  have hH0 (t : ℝ) : H 0 t = f (p + R * Complex.exp (2 * π * I * t)) - f p := by
    simp [H, radius]
  have hH1 (t : ℝ) : H 1 t = f (p + ρ * Complex.exp (2 * π * I * t)) - f p := by
    simp [H, radius]
  have hαc : ContinuousOn (H 0) (Icc 0 1) :=
    hHc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨by simp, ht⟩)
  obtain ⟨M, hM, hMe⟩ := exists_continuousOn_log_lift hαc (hHne 0 (by simp))
  have hMw := hwind M hM (by simpa only [hH0, sub_zero] using hMe)
  have hchange := lift_change_eq_of_homotopy hHc (fun s _ => hHper s) hHne hM hL hMe
    (by simpa only [hH1, sub_zero] using hLe)
  exact hchange.symm.trans hMw

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
