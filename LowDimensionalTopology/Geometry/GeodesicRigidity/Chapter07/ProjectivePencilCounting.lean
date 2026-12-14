module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter03.ProjectiveChordCrossRatio
public import Mathlib.Data.Set.Countable
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith

public section

open Set

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

private theorem affineImage_of_scaled_lift
    (A : Matrix.GeneralLinearGroup (Fin 3) ℝ) (a w : ℂ) (r : ℝ)
    (h : complexAffineLift w = r • A.val.mulVec (complexAffineLift a)) :
    projectiveAffineDenominator A.val a ≠ 0 ∧ projectiveAffineImage A.val a = w := by
  have hr : r ≠ 0 := by
    intro hr
    have hh := congrFun h (2 : Fin 3)
    simp [hr, complexAffineLift] at hh
  have h' : A.val.mulVec (complexAffineLift a) = r⁻¹ • complexAffineLift w := by
    rw [h, smul_smul, inv_mul_cancel₀ hr, one_smul]
  obtain ⟨hd, hw⟩ := projectiveAffineImage_eq_of_mulVec A.val (inv_ne_zero hr) h'
  exact ⟨hd.trans_ne (inv_ne_zero hr), hw⟩

theorem projective_pencil_counting
    (A : Matrix.GeneralLinearGroup (Fin 3) ℝ) (a : ℂ)
    {S : Set ℂ} (hS : S.Countable) {T : Set ℝ} (hT : ¬ T.Countable)
    (hinc : ∀ t ∈ T, ∃ w ∈ S, ∃ r s : ℝ,
      complexAffineLift w = r • A.val.mulVec (complexAffineLift a) +
        s • A.val.mulVec ![1, t, 0]) :
    ∃ w ∈ S, projectiveAffineDenominator A.val a ≠ 0 ∧
      projectiveAffineImage A.val a = w := by
  classical
  by_contra hnone
  choose w hw r s heq using fun t : T => hinc t t.property
  have hs (t : T) : s t ≠ 0 := by
    intro hzero
    have h := heq t
    rw [hzero, zero_smul, add_zero] at h
    exact hnone ⟨w t, hw t, affineImage_of_scaled_lift A a (w t) (r t) h⟩
  let W : T → S := fun t => ⟨w t, hw t⟩
  have hW : Function.Injective W := by
    intro t u htu
    have hwtu : w t = w u := congrArg Subtype.val htu
    have hm : A.val.mulVec (r t • complexAffineLift a + s t • ![1, (t : ℝ), 0]) =
        A.val.mulVec (r u • complexAffineLift a + s u • ![1, (u : ℝ), 0]) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
      exact (heq t).symm.trans ((congrArg complexAffineLift hwtu).trans (heq u))
    have hv := Matrix.mulVec_injective_of_isUnit A.isUnit hm
    have h₂ := congrFun hv (2 : Fin 3)
    have h₀ := congrFun hv (0 : Fin 3)
    have h₁ := congrFun hv (1 : Fin 3)
    change r t * 1 + s t * 0 = r u * 1 + s u * 0 at h₂
    change r t * a.re + s t * 1 = r u * a.re + s u * 1 at h₀
    change r t * a.im + s t * (t : ℝ) = r u * a.im + s u * (u : ℝ) at h₁
    have hr : r t = r u := by linarith only [h₂]
    have hss : s t = s u := by rw [hr] at h₀; linarith only [h₀]
    apply Subtype.ext
    apply mul_left_cancel₀ (hs t)
    rw [hr, ← hss] at h₁
    exact add_left_cancel h₁
  let : Countable S := hS.to_subtype
  let : Countable T := hW.countable
  exact hT (Set.to_countable T)

end LowDimensionalTopology.Geometry.GeodesicRigidity
