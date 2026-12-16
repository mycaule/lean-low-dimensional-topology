module

public import LowDimensionalTopology.Geometry.Quasiconformal.BeltramiScalarRegularity
public import LowDimensionalTopology.External.LiZhongQC.Basic

/-!
# Smoothness of the same C1 Beltrami solution

The original pointwise Beltrami equation gives the uniformly elliptic
scalar equations of the real and imaginary parts. Scalar interior
regularity upgrades these same continuous functions to C∞. The original
plane function is then their original complex combination, with no
normalization, injectivity or change of coefficient.

The scalar interior-regularity proof is due to Alejandro Soto Franco,
EllipticPDE, Apache-2.0, with attribution retained in the selected external
proof files. The coefficient matrix and Beltrami specialization are proved
in this project.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Complex MeasureTheory Filter
open EllipticPdes.Sobolev EllipticPdes.Regularity

namespace LowDimensionalTopology.Geometry.Quasiconformal

local notation "PlaneCoordinates" => EuclideanSpace ℝ (Fin 2)

private def beltramiPlaneEquiv : PlaneCoordinates ≃L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

private def smoothBeltramiScalarOperator {μ : ℂ → ℂ} {k : ℝ}
    (hk : k < 1) (hμ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ)
    (hb : ∀ z, ‖μ z‖ ≤ k) : SmoothOpOn 2 (univ : Set PlaneCoordinates) where
  a x i j := beltramiEllipticMatrix (μ (beltramiPlaneEquiv x)) i j
  lam := (1 - k) ^ 2
  lam_pos := sq_pos_of_pos (sub_pos.mpr hk)
  contDiffOn i j := ((beltramiEllipticMatrix_contDiff hk hμ hb i j).comp
    beltramiPlaneEquiv.contDiff).contDiffOn
  elliptic := Eventually.of_forall fun x ξ =>
    beltramiEllipticMatrix_coercive hk (hb (beltramiPlaneEquiv x)) ξ
  b _ _ := 0
  c _ := 0
  b_smooth _ := contDiff_const.contDiffOn
  c_smooth := contDiff_const.contDiffOn

private theorem beltrami_real_coordinates_contDiff {μ f : ℂ → ℂ} {k : ℝ}
    (hk : k < 1) (hμ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ)
    (hb : ∀ z, ‖μ z‖ ≤ k) (hf : ContDiff ℝ 1 f)
    (hPDE : ∀ z, LiZhongQC.dzbar f z = μ z * LiZhongQC.dz f z) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : PlaneCoordinates => (f (beltramiPlaneEquiv x)).re) := by
  let u : PlaneCoordinates → ℝ := fun x => (f (beltramiPlaneEquiv x)).re
  let v : PlaneCoordinates → ℝ := fun x => (f (beltramiPlaneEquiv x)).im
  have hfc : ContDiff ℝ 1 (fun x : PlaneCoordinates => f (beltramiPlaneEquiv x)) :=
    hf.comp beltramiPlaneEquiv.contDiff
  have hu : ContDiff ℝ 1 u := Complex.reCLM.contDiff.comp hfc
  have hv : ContDiff ℝ 1 v := Complex.imCLM.contDiff.comp hfc
  apply c1_elliptic_conjugate_contDiff (smoothBeltramiScalarOperator hk hμ hb)
    (fun _ _ => rfl) (fun _ => rfl) hu hv
  intro x
  have hDu : HasFDerivAt u
      (Complex.reCLM.comp ((fderiv ℝ f (beltramiPlaneEquiv x)).comp
        (beltramiPlaneEquiv : PlaneCoordinates →L[ℝ] ℂ))) x :=
    Complex.reCLM.hasFDerivAt.comp x
      ((hf.differentiable one_ne_zero (beltramiPlaneEquiv x)).hasFDerivAt.comp x
        beltramiPlaneEquiv.hasFDerivAt)
  have hDv : HasFDerivAt v
      (Complex.imCLM.comp ((fderiv ℝ f (beltramiPlaneEquiv x)).comp
        (beltramiPlaneEquiv : PlaneCoordinates →L[ℝ] ℂ))) x :=
    Complex.imCLM.hasFDerivAt.comp x
      ((hf.differentiable one_ne_zero (beltramiPlaneEquiv x)).hasFDerivAt.comp x
        beltramiPlaneEquiv.hasFDerivAt)
  have hu₀ : partialD 0 u x = (fderiv ℝ f (beltramiPlaneEquiv x) 1).re := by
    simp [partialD, hDu.fderiv, beltramiPlaneEquiv]
  have hu₁ : partialD 1 u x = (fderiv ℝ f (beltramiPlaneEquiv x) I).re := by
    simp [partialD, hDu.fderiv, beltramiPlaneEquiv]
  have hv₀ : partialD 0 v x = (fderiv ℝ f (beltramiPlaneEquiv x) 1).im := by
    simp [partialD, hDv.fderiv, beltramiPlaneEquiv]
  have hv₁ : partialD 1 v x = (fderiv ℝ f (beltramiPlaneEquiv x) I).im := by
    simp [partialD, hDv.fderiv, beltramiPlaneEquiv]
  simpa only [smoothBeltramiScalarOperator, Fin.sum_univ_two, hu₀, hu₁, hv₀, hv₁] using
    beltramiEllipticMatrix_flux hk hb hPDE (beltramiPlaneEquiv x)

/-- A C1 solution of the original uniformly elliptic smooth-coefficient
Beltrami equation is C∞, with exactly the same coefficient and function.
Compact support is unnecessary for this interior regularity argument. -/
theorem contDiff_of_smooth_beltrami_C1 {μ f : ℂ → ℂ} {k : ℝ}
    (hk : k < 1) (hμ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ)
    (hb : ∀ z, ‖μ z‖ ≤ k) (hf : ContDiff ℝ 1 f)
    (hPDE : ∀ z, LiZhongQC.dzbar f z = μ z * LiZhongQC.dz f z) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := by
  have hu := beltrami_real_coordinates_contDiff hk hμ hb hf hPDE
  have hrot : ContDiff ℝ 1 (fun z => -I * f z) := contDiff_const.mul hf
  have hrotPDE : ∀ z, LiZhongQC.dzbar (fun w => -I * f w) z =
      μ z * LiZhongQC.dz (fun w => -I * f w) z := by
    intro z
    have hD := fderiv_const_mul (hf.differentiable one_ne_zero z) (-I)
    dsimp only [LiZhongQC.dzbar, LiZhongQC.dz]
    rw [hD]
    simp only [smul_apply, smul_eq_mul]
    have h := hPDE z
    dsimp only [LiZhongQC.dzbar, LiZhongQC.dz] at h
    linear_combination -I * h
  have hv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : PlaneCoordinates => (f (beltramiPlaneEquiv x)).im) := by
    have h := beltrami_real_coordinates_contDiff hk hμ hb hrot hrotPDE
    simpa only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, neg_zero, zero_mul, neg_mul, one_mul, zero_sub, neg_neg] using h
  have hcomplex : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : PlaneCoordinates => f (beltramiPlaneEquiv x)) := by
    have h := Complex.equivRealProdCLM.symm.contDiff.comp (hu.prodMk hv)
    simpa only [Function.comp_def, Complex.equivRealProdCLM_symm_apply, Complex.re_add_im] using h
  have hback := hcomplex.comp beltramiPlaneEquiv.symm.contDiff
  simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using hback

/-- The original compact smooth Beltrami regularity predicate is proved
for its original arbitrary C1 solution, without replacing any data. -/
theorem smoothCompactBeltramiRegularity :
    ∀ (μ f : ℂ → ℂ) (k : ℝ),
      k < 1 →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ →
      HasCompactSupport μ →
      (∀ z, ‖μ z‖ ≤ k) →
      ContDiff ℝ 1 f →
      (∀ z, LiZhongQC.dzbar f z = μ z * LiZhongQC.dz f z) →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := by
  intro μ f k hk hμ _ hb hf hPDE
  exact contDiff_of_smooth_beltrami_C1 hk hμ hb hf hPDE

end LowDimensionalTopology.Geometry.Quasiconformal
