module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerKoszulPullback
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.Linarith

/-!
# Closed finite Hermitian forms and coefficient derivatives

The cyclic derivative identity for the original real fundamental form
forces symmetry of the holomorphic coefficient slots. The proof evaluates
that identity on the real and imaginary coordinate vectors.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped ComplexConjugate ContDiff Matrix.Norms.Elementwise

namespace LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerCoordinateContract

theorem hermitian_smul_smul {n : ℕ} (H : Coeff n) (x u v : E n) (a b : ℂ) :
    hermitian H x (a • u) (b • v) = a * conj b * hermitian H x u v := by
  simp only [hermitian, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem hermitian_smul_left {n : ℕ} (H : Coeff n) (x u v : E n) (a : ℂ) :
    hermitian H x (a • u) v = a * hermitian H x u v := by
  simpa using hermitian_smul_smul H x u v a 1

theorem hermitian_smul_right {n : ℕ} (H : Coeff n) (x u v : E n) (a : ℂ) :
    hermitian H x u (a • v) = conj a * hermitian H x u v := by
  simpa using hermitian_smul_smul H x u v 1 a

theorem omega_complex_structure {n : ℕ} (H : Coeff n) (x u v : E n) :
    omega H x (Complex.I • u) v = -omega H x u (Complex.I • v) ∧
      omega H x (Complex.I • u) (Complex.I • v) = omega H x u v := by
  simp only [omega, metric, hermitian_smul_left, hermitian_smul_right, Complex.conj_I]
  constructor <;> simp [Complex.mul_re, Complex.mul_im]

theorem coefficient_from_omega {n : ℕ} (H : Coeff n) (x : E n) (j k : Fin n) :
    H x j k =
      (-1 / 2 : ℂ) * (omega H x (Complex.I • basis j) (basis k) : ℂ) -
        (Complex.I / 2) * (omega H x (basis j) (basis k) : ℂ) := by
  have hb : hermitian H x (basis j) (basis k) = H x j k := by
    simp [hermitian, basis, Pi.single_apply]
  apply Complex.ext <;>
    simp [omega, metric, hermitian_smul_left, hb, Complex.mul_re, Complex.mul_im]; ring

/-- The cyclic identity of the actual real fundamental form yields the
lower-slot symmetry of its holomorphic coefficient derivatives. -/
theorem dz_coefficient_symm_of_cyclic {n : ℕ} (H : Coeff n) (x : E n)
    (hH : DifferentiableAt ℝ (metricOperator H) x)
    (hcyclic : ∀ u v w : E n,
      fderiv ℝ (fun t => omega H t v w) x u -
        fderiv ℝ (fun t => omega H t u w) x v +
        fderiv ℝ (fun t => omega H t u v) x w = 0)
    (k l q : Fin n) :
    dz (fun t => H t k q) l x = dz (fun t => H t l q) k x := by
  let D (a u v : E n) := fderiv ℝ (fun t => omega H t u v) x a
  have homega (u v : E n) : DifferentiableAt ℝ (fun t => omega H t u v) x := by
    exact (hH.clm_apply (differentiableAt_const (Complex.I • u))).clm_apply
      (differentiableAt_const v)
  have mixed (a u v : E n) : D a (Complex.I • u) v = -D a u (Complex.I • v) := by
    have hf : (fun t => omega H t (Complex.I • u) v) =
        (fun t => -omega H t u (Complex.I • v)) :=
      funext fun t => (omega_complex_structure H t u v).1
    have hh := congrArg (fun f : E n → ℝ => fderiv ℝ f x a) hf
    simpa only [fderiv_fun_neg, neg_apply] using hh
  have both (a u v : E n) :
      D a (Complex.I • u) (Complex.I • v) = D a u v := by
    have hf : (fun t => omega H t (Complex.I • u) (Complex.I • v)) =
        (fun t => omega H t u v) :=
      funext fun t => (omega_complex_structure H t u v).2
    exact congrArg (fun f : E n → ℝ => fderiv ℝ f x a) hf
  have derivative (r s : Fin n) (a : E n) :
      fderiv ℝ (fun t => H t r s) x a =
        (-1 / 2 : ℂ) * (D a (Complex.I • basis r) (basis s) : ℂ) -
          (Complex.I / 2) * (D a (basis r) (basis s) : ℂ) := by
    have he (u v : E n) := Complex.ofRealCLM.hasFDerivAt.comp x
      (homega u v).hasFDerivAt
    have hh := ((he (Complex.I • basis r) (basis s)).const_mul (-1 / 2 : ℂ)).sub
      ((he (basis r) (basis s)).const_mul (Complex.I / 2))
    have hh' := hh.congr_of_eventuallyEq (Eventually.of_forall fun t =>
      coefficient_from_omega H t r s)
    simpa only [D, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul] using
      congrArg (fun L : E n →L[ℝ] ℂ => L a) hh'.fderiv
  have h1 := hcyclic (basis l) (Complex.I • basis k) (basis q)
  have h2 := hcyclic (Complex.I • basis l) (basis k) (basis q)
  have h3 := hcyclic (Complex.I • basis l) (Complex.I • basis k) (basis q)
  have h4 := hcyclic (basis l) (basis k) (basis q)
  have hm := mixed (basis q) (basis l) (basis k)
  have hb := both (basis q) (basis l) (basis k)
  change D (basis l) (Complex.I • basis k) (basis q) -
    D (Complex.I • basis k) (basis l) (basis q) +
    D (basis q) (basis l) (Complex.I • basis k) = 0 at h1
  change D (Complex.I • basis l) (basis k) (basis q) -
    D (basis k) (Complex.I • basis l) (basis q) +
    D (basis q) (Complex.I • basis l) (basis k) = 0 at h2
  change D (Complex.I • basis l) (Complex.I • basis k) (basis q) -
    D (Complex.I • basis k) (Complex.I • basis l) (basis q) +
    D (basis q) (Complex.I • basis l) (Complex.I • basis k) = 0 at h3
  change D (basis l) (basis k) (basis q) - D (basis k) (basis l) (basis q) +
    D (basis q) (basis l) (basis k) = 0 at h4
  apply sub_eq_zero.mp
  apply Complex.ext <;>
    norm_num [dz, derivative, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im] <;>
    linarith [h1, h2, h3, h4, hm, hb]

end LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerCoordinateContract
