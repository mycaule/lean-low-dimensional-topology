module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter10.SeparatedPencilProduct
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Tactic.FieldSimp

public section
noncomputable section

open Set
open scoped MatrixGroups OnePoint ComplexConjugate

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

def circleCayleyProjectivity : PGL(2, ℂ) :=
  projectivizeMatrix !![Complex.I, 1; -Complex.I, 1] (by
    rw [Matrix.det_fin_two_of, mul_one, one_mul, sub_neg_eq_add, ← two_mul]
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero)

theorem circleCayley_denominator (x : ℝ) : (1 : ℂ) - Complex.I * x ≠ 0 := by
  intro he
  have := congrArg Complex.re he
  norm_num [Complex.mul_re] at this

@[expose] def circleCayley (z : OnePoint ℝ) : Circle :=
  z.elim (-1) fun x ↦ Circle.ofConjDivSelf (1 - Complex.I * x) (circleCayley_denominator x)

@[simp] theorem circleCayley_coe (x : ℝ) :
    (circleCayley (x : OnePoint ℝ) : ℂ) = (1 + Complex.I * x) / (1 - Complex.I * x) := by
  rw [circleCayley, OnePoint.elim_some]
  simp [Circle.ofConjDivSelf]

@[simp] theorem circleCayley_infty : circleCayley ∞ = -1 := by simp [circleCayley]

theorem circleCayley_action (x : OnePoint ℝ) :
    circleCayleyProjectivity • OnePoint.map Complex.ofRealHom x =
      ((circleCayley x : ℂ) : OnePoint ℂ) := by
  cases x with
  | infty =>
    simp [circleCayleyProjectivity, projectivizeMatrix, OnePoint.smul_infty_eq_ite,
      Matrix.GeneralLinearGroup.mkOfDetNeZero, Complex.I_ne_zero]
  | coe x =>
    have hd : -(Complex.I * (x : ℂ)) + 1 ≠ 0 := by
      simpa only [sub_eq_add_neg, add_comm] using circleCayley_denominator x
    simp [circleCayleyProjectivity, projectivizeMatrix, OnePoint.smul_some_eq_ite, hd,
      Matrix.GeneralLinearGroup.mkOfDetNeZero, circleCayley_coe, sub_eq_add_neg, add_comm]

theorem circleCayley_injective : Function.Injective circleCayley := by
  intro x y he
  have h := congrArg (fun z : Circle ↦ ((z : ℂ) : OnePoint ℂ)) he
  rw [← circleCayley_action, ← circleCayley_action] at h
  have hm : OnePoint.map Complex.ofRealHom x = OnePoint.map Complex.ofRealHom y :=
    MulAction.injective circleCayleyProjectivity h
  exact Option.map_injective Complex.ofReal_injective hm

theorem circleCayley_surjective : Function.Surjective circleCayley := by
  intro z
  by_cases hz : z = -1
  · exact ⟨∞, by rw [circleCayley_infty, hz]⟩
  let v : ℂ := z
  have hnorm : v.re ^ 2 + v.im ^ 2 = 1 := by
    simpa only [v, sq, ← Complex.normSq_apply] using Circle.normSq_coe z
  have hpos : 1 + v.re ≠ 0 := by
    intro hn
    have hr : v.re = -1 := by linarith
    have hi : v.im = 0 := sq_eq_zero_iff.mp (by nlinarith [hnorm, hr])
    apply hz
    apply Subtype.ext
    exact Complex.ext (by simpa [v] using hr) (by simpa [v] using hi)
  let s := v.im / (1 + v.re)
  have hs : s * (1 + v.re) = v.im := div_mul_cancel₀ _ hpos
  have hre : 1 = v.re + v.im * s := by
    apply mul_right_cancel₀ hpos
    rw [add_mul, mul_assoc, hs]
    nlinarith [hnorm]
  have him : s = -(v.re * s) + v.im := by linear_combination hs
  refine ⟨(s : OnePoint ℝ), Subtype.ext ?_⟩
  rw [circleCayley_coe]
  change (1 + Complex.I * (s : ℂ)) / (1 - Complex.I * s) = v
  apply (div_eq_iff (circleCayley_denominator s)).mpr
  apply Complex.ext
  · simpa [Complex.mul_re, Complex.mul_im] using hre
  · simpa [Complex.mul_re, Complex.mul_im] using him

@[expose] def circleCayleyEquiv : OnePoint ℝ ≃ Circle := Equiv.ofBijective circleCayley
  ⟨circleCayley_injective, circleCayley_surjective⟩

theorem complexify_pgl_smul (p : PGL(2, ℝ)) (x : OnePoint ℝ) :
    OnePoint.map Complex.ofRealHom (p • x) =
      Matrix.ProjGenLinGroup.map Complex.ofRealHom p • OnePoint.map Complex.ofRealHom x := by
  induction p using Matrix.ProjGenLinGroup.induction_on with
  | mk g => simpa only [Matrix.ProjGenLinGroup.map_mk, OnePoint.pglMk_smul] using
      OnePoint.map_smul Complex.ofRealHom g x

end LowDimensionalTopology.Geometry.GeodesicRigidity
