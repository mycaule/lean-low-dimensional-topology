module

public import LowDimensionalTopology.External.LiZhongQC.Basic

/-!
# The scalar elliptic matrix of the original Beltrami equation

The pointwise equation for the original coefficient and function gives
two scalar flux identities. The same symmetric matrix is smooth and
uniformly elliptic under the original strict coefficient bound.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex
open scoped ComplexConjugate

namespace LowDimensionalTopology.Geometry.Quasiconformal

/-- The real symmetric divergence-form coefficient of a Beltrami
coefficient, in the original real and imaginary coordinate order. -/
def beltramiEllipticMatrix (c : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![((1 - c.re) ^ 2 + c.im ^ 2) / (1 - normSq c),
      (-2 * c.im) / (1 - normSq c)],
    ![(-2 * c.im) / (1 - normSq c),
      ((1 + c.re) ^ 2 + c.im ^ 2) / (1 - normSq c)]]

theorem beltramiEllipticMatrix_den_pos {c : ℂ} {k : ℝ}
    (hk : k < 1) (hc : ‖c‖ ≤ k) : 0 < 1 - normSq c := by
  rw [← Complex.sq_norm]
  have hn := hc.trans_lt hk
  nlinarith [norm_nonneg c]

/-- The actual quadratic form is a complex squared norm divided by the
strictly positive ellipticity denominator. -/
theorem beltramiEllipticMatrix_quadratic (c : ℂ) (v : Fin 2 → ℝ) :
    (∑ i, ∑ j, beltramiEllipticMatrix c i j * v i * v j) =
      ‖(⟨v 0, v 1⟩ : ℂ) - c * conj (⟨v 0, v 1⟩ : ℂ)‖ ^ 2 / (1 - normSq c) := by
  simp [beltramiEllipticMatrix, Fin.sum_univ_two, Complex.sq_norm,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- A strict uniform bound gives a positive uniform lower bound on the
same scalar quadratic form. No solution or injectivity premise is used. -/
theorem beltramiEllipticMatrix_coercive {c : ℂ} {k : ℝ}
    (hk : k < 1) (hc : ‖c‖ ≤ k) (v : Fin 2 → ℝ) :
    (1 - k) ^ 2 * ∑ i, (v i) ^ 2 ≤
      ∑ i, ∑ j, beltramiEllipticMatrix c i j * v i * v j := by
  let z : ℂ := ⟨v 0, v 1⟩
  have hd : 0 < 1 - normSq c := beltramiEllipticMatrix_den_pos hk hc
  have hd1 : 1 - normSq c ≤ 1 := by
    rw [← Complex.sq_norm]
    nlinarith [sq_nonneg ‖c‖]
  have hlower : (1 - k) * ‖z‖ ≤ ‖z - c * conj z‖ := by
    have htri := norm_sub_norm_le z (c * conj z)
    rw [norm_mul, norm_conj] at htri
    have hmul := mul_le_mul_of_nonneg_right hc (norm_nonneg z)
    nlinarith
  have hsquare : (1 - k) ^ 2 * ‖z‖ ^ 2 ≤ ‖z - c * conj z‖ ^ 2 := by
    have h := (sq_le_sq₀ (mul_nonneg (sub_nonneg.mpr hk.le) (norm_nonneg z))
      (norm_nonneg (z - c * conj z))).2 hlower
    simpa only [mul_pow] using h
  have hdivide : ‖z - c * conj z‖ ^ 2 ≤
      ‖z - c * conj z‖ ^ 2 / (1 - normSq c) := by
    apply (le_div_iff₀ hd).2
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hd1 (sq_nonneg ‖z - c * conj z‖)
  rw [beltramiEllipticMatrix_quadratic]
  have hz : (∑ i, (v i) ^ 2) = ‖z‖ ^ 2 := by
    simp [z, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hz]
  exact hsquare.trans hdivide

/-- Smoothness of the original coefficient gives smoothness of every
entry of its actual elliptic matrix. -/
theorem beltramiEllipticMatrix_contDiff {μ : ℂ → ℂ} {k : ℝ}
    (hk : k < 1) (hμ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ)
    (hb : ∀ z, ‖μ z‖ ≤ k) (i j : Fin 2) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => beltramiEllipticMatrix (μ z) i j) := by
  have hr := Complex.reCLM.contDiff.comp hμ
  have hi := Complex.imCLM.contDiff.comp hμ
  have hn : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => normSq (μ z)) := by
    simpa only [Complex.sq_norm] using hμ.norm_sq ℂ
  have hd := (contDiff_const (c := (1 : ℝ))).sub hn
  have hd0 : ∀ z, 1 - normSq (μ z) ≠ 0 :=
    fun z => (beltramiEllipticMatrix_den_pos hk (hb z)).ne'
  have h00 := ((((contDiff_const (c := (1 : ℝ))).sub hr).pow 2).add (hi.pow 2)).fun_div hd hd0
  have h01 := ((contDiff_const (c := (-2 : ℝ))).mul hi).fun_div hd hd0
  have h11 := ((((contDiff_const (c := (1 : ℝ))).add hr).pow 2).add (hi.pow 2)).fun_div hd hd0
  fin_cases i <;> fin_cases j
  · simpa [beltramiEllipticMatrix] using h00
  · simpa [beltramiEllipticMatrix] using h01
  · simpa [beltramiEllipticMatrix] using h01
  · simpa [beltramiEllipticMatrix] using h11

/-- The pointwise Beltrami equation for the same function gives the two
real flux identities. It does not replace that function by a normalized
solution, and it needs no homeomorphism or nonzero-derivative premise. -/
theorem beltramiEllipticMatrix_flux {μ f : ℂ → ℂ} {k : ℝ}
    (hk : k < 1) (hb : ∀ z, ‖μ z‖ ≤ k)
    (hPDE : ∀ z, LiZhongQC.dzbar f z = μ z * LiZhongQC.dz f z) (z : ℂ) :
    (beltramiEllipticMatrix (μ z) 0 0 * (fderiv ℝ f z 1).re +
      beltramiEllipticMatrix (μ z) 1 0 * (fderiv ℝ f z I).re =
        (fderiv ℝ f z I).im) ∧
    (beltramiEllipticMatrix (μ z) 0 1 * (fderiv ℝ f z 1).re +
      beltramiEllipticMatrix (μ z) 1 1 * (fderiv ℝ f z I).re =
        -(fderiv ℝ f z 1).im) := by
  have hd : 1 - normSq (μ z) ≠ 0 :=
    (beltramiEllipticMatrix_den_pos hk (hb z)).ne'
  have he := hPDE z
  dsimp only [LiZhongQC.dzbar, LiZhongQC.dz] at he
  have hB : fderiv ℝ f z 1 + I * fderiv ℝ f z I =
      μ z * (fderiv ℝ f z 1 - I * fderiv ℝ f z I) := by
    linear_combination 2 * he
  have hR := congrArg Complex.re hB
  have hI := congrArg Complex.im hB
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_add] at hR hI
  constructor
  · simp [beltramiEllipticMatrix]
    field_simp [hd]
    simp only [Complex.normSq_apply]
    linear_combination (1 - (μ z).re) * hR - (μ z).im * hI
  · simp [beltramiEllipticMatrix]
    field_simp [hd]
    simp only [Complex.normSq_apply]
    linear_combination -(μ z).im * hR + (1 + (μ z).re) * hI

end LowDimensionalTopology.Geometry.Quasiconformal
