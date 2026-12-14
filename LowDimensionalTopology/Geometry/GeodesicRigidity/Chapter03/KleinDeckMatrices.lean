module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter03.ProjectiveChordCrossRatio
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Matrix
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

open Hyperbolic

/-- The quadratic matrix entries for the action of an element of `SL(2, ℝ)` in Klein coordinates. -/
def kleinDeckMatrixEntries (a b c d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a ^ 2 - c ^ 2 - b ^ 2 + d ^ 2, -2*a*b + 2*c*d, a ^ 2 - c ^ 2 + b ^ 2 - d ^ 2;
     -2*a*c + 2*b*d, 2*a*d + 2*b*c, -2*a*c - 2*b*d;
     a ^ 2 + c ^ 2 - b ^ 2 - d ^ 2, -2*a*b - 2*c*d, a ^ 2 + c ^ 2 + b ^ 2 + d ^ 2]

private theorem deckMatrix_det (a b c d : ℝ) :
    (kleinDeckMatrixEntries a b c d).det = 8 * (a*d - b*c) ^ 3 := by
  simp [kleinDeckMatrixEntries, det_fin_three]
  ring

private def rawColumn (z : ℂ) : Fin 3 → ℝ := ![Complex.normSq z - 1, -2*z.re, Complex.normSq z + 1]

private theorem raw_div (u v : ℂ) (hv : v ≠ 0) :
    Complex.normSq v • rawColumn (u / v) =
      ![Complex.normSq u - Complex.normSq v, -2 * (u.re*v.re + u.im*v.im),
        Complex.normSq u + Complex.normSq v] := by
  have hd := (Complex.normSq_pos.mpr hv).ne'
  funext i
  fin_cases i <;> simp [rawColumn, Complex.div_re] <;> field_simp [hd]

private theorem raw_smul (g : SL(2, ℝ)) (z : ℍ) :
    (kleinDeckMatrixEntries (g 0 0) (g 0 1) (g 1 0) (g 1 1)).mulVec (rawColumn z) =
      (2 * Complex.normSq (UpperHalfPlane.denom g z)) • rawColumn ((g • z : ℍ) : ℂ) := by
  let u := UpperHalfPlane.num (g : GL (Fin 2) ℝ) (z : ℂ)
  let v := UpperHalfPlane.denom (g : GL (Fin 2) ℝ) (z : ℂ)
  have hv : v ≠ 0 := UpperHalfPlane.denom_ne_zero _ z
  have he : ((g • z : ℍ) : ℂ) = u / v :=
    UpperHalfPlane.coe_smul_of_det_pos (g := (g : GL (Fin 2) ℝ)) (by simp) z
  change _ = (2 * Complex.normSq v) • rawColumn ((g • z : ℍ) : ℂ)
  rw [he, ← smul_smul, raw_div u v hv]
  funext i
  fin_cases i <;>
    simp [kleinDeckMatrixEntries, rawColumn, u, v, UpperHalfPlane.num, UpperHalfPlane.denom,
      Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

private theorem raw_klein (z : ℍ) :
    rawColumn z =
      (Complex.normSq (z : ℂ) + 1) • complexAffineLift (halfPlaneKleinCoordinate z) := by
  have hs : z.re ^ 2 + z.im ^ 2 + 1 ≠ 0 := by positivity
  have hn : Complex.normSq (z : ℂ) = z.re ^ 2 + z.im ^ 2 := by
    simp [Complex.normSq_apply, sq]
  funext i
  fin_cases i <;> simp [rawColumn, hn, complexAffineLift, halfPlaneKleinCoordinate_explicit] <;>
    field_simp [hs]

def kleinDeckMatrix (g : SL(2, ℝ)) : GL (Fin 3) ℝ :=
  let M := kleinDeckMatrixEntries (g 0 0) (g 0 1) (g 1 0) (g 1 1)
  have hd : M.det ≠ 0 := by
    have h := g.property
    rw [det_fin_two] at h
    change (kleinDeckMatrixEntries (g 0 0) (g 0 1) (g 1 0) (g 1 1)).det ≠ 0
    rw [deckMatrix_det, h]
    norm_num
  GeneralLinearGroup.mkOfDetNeZero M hd

def kleinDeckEquiv (g : SL(2, ℝ)) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  let M := kleinDeckMatrix g
  M.val.toLinearEquiv' (M.val.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr M.det_ne_zero))

theorem kleinDeckEquiv_column (g : SL(2, ℝ)) (z : ℍ) :
    ∃ s : ℝ, 0 < s ∧ kleinDeckEquiv g (complexAffineLift (halfPlaneKleinCoordinate z)) =
      s • complexAffineLift (halfPlaneKleinCoordinate (g • z)) := by
  let weight := fun w : ℍ => Complex.normSq (w : ℂ) + 1
  have hw (w : ℍ) : 0 < weight w := add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) zero_lt_one
  let d := 2 * Complex.normSq (UpperHalfPlane.denom g z)
  have hd : 0 < d := mul_pos (by norm_num) (UpperHalfPlane.normSq_denom_pos _ z.im_ne_zero)
  let s := d * weight (g • z) / weight z
  refine ⟨s, div_pos (mul_pos hd (hw _)) (hw _), ?_⟩
  apply smul_right_injective (Fin 3 → ℝ) (hw z).ne'
  change weight z • kleinDeckEquiv g (complexAffineLift (halfPlaneKleinCoordinate z)) =
    weight z • (s • complexAffineLift (halfPlaneKleinCoordinate (g • z)))
  rw [← (kleinDeckEquiv g).map_smul]
  change (kleinDeckMatrixEntries (g 0 0) (g 0 1) (g 1 0) (g 1 1)).mulVec
      ((Complex.normSq (z : ℂ) + 1) • complexAffineLift (halfPlaneKleinCoordinate z)) = _
  rw [← raw_klein, raw_smul, raw_klein (g • z), smul_smul, smul_smul]
  congr 1
  change d * weight (g • z) = weight z * s
  dsimp only [s]
  rw [mul_comm (weight z), div_mul_cancel₀ _ (hw z).ne']

theorem kleinDeckMatrix_column (g : SL(2, ℝ)) (z : ℍ) :
    ∃ s : ℝ, 0 < s ∧ (kleinDeckMatrix g).val.mulVec (complexAffineLift
      (halfPlaneKleinCoordinate z)) = s • complexAffineLift (halfPlaneKleinCoordinate (g • z)) :=
  kleinDeckEquiv_column g z

end LowDimensionalTopology.Geometry.GeodesicRigidity
