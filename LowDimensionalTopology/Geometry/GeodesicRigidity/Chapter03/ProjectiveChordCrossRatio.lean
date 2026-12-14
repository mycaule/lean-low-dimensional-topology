module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter02.KleinDistance
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

open Set AffineMap

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

noncomputable section

def complexAffineLift (z : ℂ) : Fin 3 → ℝ := ![z.re, z.im, 1]

def projectiveAffineDenominator (A : Matrix (Fin 3) (Fin 3) ℝ) (z : ℂ) : ℝ :=
  A.mulVec (complexAffineLift z) 2

def projectiveAffineImage (A : Matrix (Fin 3) (Fin 3) ℝ) (z : ℂ) : ℂ :=
  let v := A.mulVec (complexAffineLift z)
  ⟨v 0 / v 2, v 1 / v 2⟩

private theorem complexAffineLift_injective : Function.Injective complexAffineLift :=
  fun _ _ h => Complex.ext (congrFun h 0) (congrFun h 1)

private theorem complexAffineLift_lineMap (a b : ℂ) (t : ℝ) :
    complexAffineLift (lineMap a b t) =
      (1 - t) • complexAffineLift a + t • complexAffineLift b := by
  rw [lineMap_apply_module]
  funext i
  fin_cases i
  · change ((1 - t) • a + t • b).re = (1 - t) * a.re + t * b.re
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
  · change ((1 - t) • a + t • b).im = (1 - t) * a.im + t * b.im
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
  · change 1 = (1 - t) * 1 + t * 1
    ring

theorem mulVec_complexAffineLift (A : Matrix (Fin 3) (Fin 3) ℝ) (z : ℂ)
    (hd : projectiveAffineDenominator A z ≠ 0) :
    A.mulVec (complexAffineLift z) =
      projectiveAffineDenominator A z • complexAffineLift (projectiveAffineImage A z) := by
  let v := A.mulVec (complexAffineLift z)
  have h₂ : v 2 ≠ 0 := hd
  funext i
  fin_cases i
  · change v 0 = v 2 * (v 0 / v 2)
    rw [mul_comm (v 2), div_mul_cancel₀ _ h₂]
  · change v 1 = v 2 * (v 1 / v 2)
    rw [mul_comm (v 2), div_mul_cancel₀ _ h₂]
  · change v 2 = v 2 * 1
    rw [mul_one]

theorem projectiveAffineImage_eq_of_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) {z w : ℂ} {s : ℝ}
    (hs : s ≠ 0) (h : A.mulVec (complexAffineLift z) = s • complexAffineLift w) :
    projectiveAffineDenominator A z = s ∧ projectiveAffineImage A z = w := by
  have hden : projectiveAffineDenominator A z = s := by
    have h₂ := congrFun h (2 : Fin 3)
    change projectiveAffineDenominator A z = s * 1 at h₂
    simpa only [mul_one] using h₂
  have hm := mulVec_complexAffineLift A z (by rwa [hden])
  rw [hden] at hm
  exact ⟨hden, complexAffineLift_injective (smul_right_injective (Fin 3 → ℝ) hs (hm.symm.trans h))⟩

theorem projectiveAffineImage_injOn (A : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    InjOn (projectiveAffineImage A.val) {z | projectiveAffineDenominator A.val z ≠ 0} := by
  intro a ha b hb heq
  let d := projectiveAffineDenominator A.val
  have h : A.val.mulVec (d b • complexAffineLift a) =
      A.val.mulVec (d a • complexAffineLift b) := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, mulVec_complexAffineLift A.val a ha,
      mulVec_complexAffineLift A.val b hb, heq]
    exact smul_comm (d b) (d a) _
  have hv := Matrix.mulVec_injective_of_isUnit A.isUnit h
  have hd : d b = d a := by
    have hc := congrFun hv (2 : Fin 3)
    change d b * 1 = d a * 1 at hc
    simpa only [mul_one] using hc
  rw [hd] at hv
  exact complexAffineLift_injective (smul_right_injective (Fin 3 → ℝ) (show d a ≠ 0 from ha) hv)

theorem lineMap_of_homogeneous_images (A : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ)
    {a b a' b' x' : ℂ} {da db dx : ℝ}
    (ha : A.mulVec (complexAffineLift a) = da • complexAffineLift a')
    (hb : A.mulVec (complexAffineLift b) = db • complexAffineLift b')
    (hx : A.mulVec (complexAffineLift (lineMap a b t)) = dx • complexAffineLift x') (hdx : dx ≠ 0) :
    x' = lineMap a' b' (t * db / dx) ∧ 1 - t * db / dx = (1 - t) * da / dx := by
  have hvec : dx • complexAffineLift x' =
      ((1 - t) * da) • complexAffineLift a' + (t * db) • complexAffineLift b' := by
    rw [← hx, complexAffineLift_lineMap, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, ha, hb, smul_smul, smul_smul]
  have hweight : dx = (1 - t) * da + t * db := by
    have h := congrFun hvec (2 : Fin 3)
    change dx * 1 = ((1 - t) * da) * 1 + (t * db) * 1 at h
    simpa only [mul_one] using h
  have hright : dx * (t * db / dx) = t * db := by rw [mul_comm dx, div_mul_cancel₀ _ hdx]
  have hleft : dx * (1 - t * db / dx) = (1 - t) * da := by
    rw [mul_sub, mul_one, hright]
    linarith only [hweight]
  refine ⟨complexAffineLift_injective (smul_right_injective (Fin 3 → ℝ) hdx ?_),
    (eq_div_iff hdx).mpr ((mul_comm _ _).trans hleft)⟩
  change dx • complexAffineLift x' = dx • complexAffineLift (lineMap a' b' (t * db / dx))
  rw [hvec, complexAffineLift_lineMap, smul_add]
  simp only [smul_smul, hleft, hright]

private theorem kleinChordCrossRatio_lineMap {a b : ℂ} (hab : a ≠ b) (t u : ℝ) :
    kleinChordCrossRatio a (lineMap a b t) (lineMap a b u) b =
      |u * (1 - t) / (t * (1 - u))| := by
  simp only [kleinChordCrossRatio, dist_lineMap_left, dist_right_lineMap, Real.norm_eq_abs,
    abs_div, abs_mul]
  have hd := pow_ne_zero 2 (dist_pos.mpr hab).ne'
  rw [← mul_div_mul_right (|u| * |1 - t|) (|t| * |1 - u|) hd]
  congr 1 <;> ring

private theorem cancel_projective_weights (t u da db dx dy : ℝ)
    (ha : da ≠ 0) (hb : db ≠ 0) (hx : dx ≠ 0) (hy : dy ≠ 0) :
    ((u * db / dy) * ((1 - t) * da / dx)) / ((t * db / dx) * ((1 - u) * da / dy)) =
      u * (1 - t) / (t * (1 - u)) := by
  let c := db * da / (dx * dy)
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero hb ha) (mul_ne_zero hx hy)
  rw [← mul_div_mul_right (u * (1 - t)) (t * (1 - u)) hc]
  congr 1 <;> dsimp [c] <;> simp only [div_eq_mul_inv, mul_inv_rev] <;> ring

theorem kleinChordCrossRatio_projectiveAffineImage (A : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    {a x y b : ℂ} (hab : a ≠ b) (hx : x ∈ openSegment ℝ a b) (hy : y ∈ openSegment ℝ a b)
    (haD : projectiveAffineDenominator A.val a ≠ 0)
    (hxD : projectiveAffineDenominator A.val x ≠ 0)
    (hyD : projectiveAffineDenominator A.val y ≠ 0)
    (hbD : projectiveAffineDenominator A.val b ≠ 0) :
    kleinChordCrossRatio (projectiveAffineImage A.val a) (projectiveAffineImage A.val x)
      (projectiveAffineImage A.val y) (projectiveAffineImage A.val b) =
        kleinChordCrossRatio a x y b := by
  rw [openSegment_eq_image_lineMap] at hx hy
  obtain ⟨t, _, rfl⟩ := hx
  obtain ⟨u, _, rfl⟩ := hy
  have ha := mulVec_complexAffineLift A.val a haD
  have hb := mulVec_complexAffineLift A.val b hbD
  obtain ⟨hx', hx₁⟩ := lineMap_of_homogeneous_images A.val t ha hb
    (mulVec_complexAffineLift A.val _ hxD) hxD
  obtain ⟨hy', hy₁⟩ := lineMap_of_homogeneous_images A.val u ha hb
    (mulVec_complexAffineLift A.val _ hyD) hyD
  have hab' : projectiveAffineImage A.val a ≠ projectiveAffineImage A.val b :=
    fun h => hab (projectiveAffineImage_injOn A haD hbD h)
  rw [hx', hy', kleinChordCrossRatio_lineMap hab', kleinChordCrossRatio_lineMap hab, hx₁, hy₁]
  exact congrArg abs (cancel_projective_weights t u _ _ _ _ haD hbD hxD hyD)

end

end LowDimensionalTopology.Geometry.GeodesicRigidity
