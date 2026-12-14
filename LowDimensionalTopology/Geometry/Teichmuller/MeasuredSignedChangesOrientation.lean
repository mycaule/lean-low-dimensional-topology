/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredChartOrientationAt

/-! A measured coordinate change has one common sign in oriented complex charts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.Measured
open Surfaces Filter
open TauCeti CategoryTheory

open Metric Complex


theorem positiveChartAt_trans_analytic
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {e : OpenPartialHomeomorph X ℂ} {d : OpenPartialHomeomorph ℂ ℂ} {p : X}
    (hp : p ∈ e.source) (hpd : e p ∈ d.source)
    (he : PositiveChartAt R e p hp)
    (hd : AnalyticAt ℂ (d : ℂ → ℂ) (e p))
    (hderiv : deriv (d : ℂ → ℂ) (e p) ≠ 0) :
    PositiveChartAt R (e.trans d) p ⟨hp, hpd⟩ := by
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  have hd' := hd.differentiableAt.restrictScalars ℝ
  have hpos : 0 < (fderiv ℝ (d : ℂ → ℂ) (e p)).det := by
    change 0 < realJacobian _ _
    rw [realJacobian_eq_norm_deriv_sq hd.differentiableAt]
    exact sq_pos_of_pos (norm_pos_iff.mpr hderiv)
  have hD : HasFDerivAt ((e.trans d) ∘ e.symm) (fderiv ℝ (d : ℂ → ℂ) (e p)) (e p) := by
    refine hd'.hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds (e.map_source hp)] with z hz
    exact congrArg d (e.right_inv hz)
  have ht := e.coe_localOrientationOfOrientedChart_eq_sign_det_smul basisOneI.orientation
    finrank_real_complex (e.trans d) hp ⟨hp, hpd⟩ hD hpos.ne'
  rw [sign_pos hpos, SignType.coe_one, one_smul] at ht
  exact (Subtype.ext ht).trans he

def stretchLinear (a b : ℝ) : ℂ →L[ℝ] ℂ :=
  a • (ofRealCLM.comp reCLM) + b • (imCLM.smulRight I)

theorem stretchLinear_det (a b : ℝ) : (stretchLinear a b).det = a * b := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI]
  simp only [Matrix.det_fin_two, LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr,
    ContinuousLinearMap.coe_coe, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp [stretchLinear]

set_option backward.isDefEq.respectTransparency false in
theorem positive_pullback {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {d : OpenPartialHomeomorph X ℂ} {f : X ≃ₜ X} {p : X}
    (hfp : f p ∈ d.source) (hd : PositiveChartAt R d (f p) hfp)
    (hf : PreservesHomologicalOrientationAt R f p) :
    PositiveChartAt R (f.toOpenPartialHomeomorph.trans d) p ⟨mem_univ _, hfp⟩ := by
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  let c := f.toOpenPartialHomeomorph.trans d
  have hc : p ∈ c.source := ⟨mem_univ _, hfp⟩
  apply (f.isOpenEmbedding.localOrientationEquiv p 2).injective
  rw [show f.isOpenEmbedding.localOrientationEquiv p 2
    (R.toRiemannSurface.complexHomologicalOrientation p) = _ from hf,
    ← show d.localOrientationOfOrientedChart hfp basisOneI.orientation finrank_real_complex =
      R.toRiemannSurface.complexHomologicalOrientation (f p) from hd]
  apply Subtype.ext
  rw [IsOpenEmbedding.coe_localOrientationEquiv, localHomologyIsoOfIsOpenEmbedding_hom]
  exact OpenPartialHomeomorph.localHomologyMap_localOrientationOfOrientedChart
    basisOneI.orientation finrank_real_complex ⟨f, f.continuous⟩ c d hc hfp
    (Filter.EventuallyEq.of_eq rfl) (fun _ h => f.injective h)

theorem signedChange_common_sign
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {p : X} {e d : OpenPartialHomeomorph X ℂ} {f : X ≃ₜ X} {a b : ℝ}
    (hp : p ∈ e.source) (hfp : f p ∈ d.source)
    (he : PositiveChartAt R e p hp) (hd : PositiveChartAt R d (f p) hfp)
    (hf : PreservesHomologicalOrientationAt R f p)
    (ha : 0 < a) (hb : 0 < b) (hchange : SignedChange p e d f a b) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ᶠ x in 𝓝 p,
        (d (f x) - d (f p)).re = s * a * (e x - e p).re ∧
        (d (f x) - d (f p)).im = s * b * (e x - e p).im := by
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨s, t, hs, ht, h⟩ := hchange
  let c := f.toOpenPartialHomeomorph.trans d
  have hc : p ∈ c.source := ⟨mem_univ _, hfp⟩
  have heq : c.localOrientationOfOrientedChart hc basisOneI.orientation finrank_real_complex =
      e.localOrientationOfOrientedChart hp basisOneI.orientation finrank_real_complex :=
    (show c.localOrientationOfOrientedChart hc basisOneI.orientation finrank_real_complex =
      R.toRiemannSurface.complexHomologicalOrientation p from
      positive_pullback R hfp hd hf).trans (Eq.symm he)
  let L := stretchLinear (s * a) (t * b)
  have hD : HasFDerivAt (c ∘ e.symm) L (e p) := by
    have hL : HasFDerivAt (fun z => L (z - e p) + d (f p)) L (e p) := by
      simpa using ((L.hasFDerivAt.comp (e p) ((hasFDerivAt_id (e p)).sub_const (e p))).add_const
        (d (f p)))
    refine hL.congr_of_eventuallyEq ?_
    filter_upwards [(e.tendsto_symm hp).eventually h, e.eventually_right_inverse' hp] with z hz hz'
    change d (f (e.symm z)) = _
    apply eq_add_of_sub_eq
    rw [hz'] at hz
    apply Complex.ext
    · simpa [L, stretchLinear, real_smul, mul_re, mul_im] using hz.1
    · simpa [L, stretchLinear, real_smul, mul_re, mul_im] using hz.2
  have hst : s = t := by
    by_contra hn
    have hdet : L.det < 0 := by
      rw [show L.det = _ from stretchLinear_det _ _]
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
        first | contradiction | nlinarith [mul_pos ha hb]
    have hm := e.coe_localOrientationOfOrientedChart_eq_sign_det_smul basisOneI.orientation
      finrank_real_complex c hp hc hD hdet.ne
    rw [sign_neg hdet, SignType.coe_neg_one, neg_one_zsmul, heq] at hm
    exact IsLocalOrientation.neg_ne
      (singularHomologyComplSingletonIsoOfOrientation _ e hp basisOneI.orientation
        finrank_real_complex) (e.localOrientationOfOrientedChart hp basisOneI.orientation
          finrank_real_complex).property hm.symm
  subst t
  exact ⟨s, hs, h⟩


end LowDimensionalTopology.Geometry.Teichmuller.Measured
