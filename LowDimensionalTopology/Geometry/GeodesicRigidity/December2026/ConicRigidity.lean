module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.December2026.OrbitConic

/-! # Five ideal points determine the Klein conic -/

@[expose] public section
noncomputable section

open Function Set Filter Metric Matrix
open scoped Topology UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

open Hyperbolic Surfaces

private def quadratic (a b c d e f x y z : ℝ) :=
  a*x^2 + b*y^2 + c*z^2 + d*x*y + e*x*z + f*y*z

private theorem conic_unique (a b c d e f : ℝ)
    (h : ∀ x y : ℝ, x^2 + y^2 = 1 → quadratic a b c d e f x y 1 = 0)
    (x y z : ℝ) : quadratic a b c d e f x y z = c * (z^2 - x^2 - y^2) := by
  have h₁ := h 1 0 (by norm_num)
  have h₂ := h (-1) 0 (by norm_num)
  have h₃ := h 0 1 (by norm_num)
  have h₄ := h 0 (-1) (by norm_num)
  have h₅ := h (3/5) (4/5) (by norm_num)
  unfold quadratic at *
  have ha : a = -c := by linarith
  have hb : b = -c := by linarith
  have he : e = 0 := by linarith
  have hf : f = 0 := by linarith
  have hd : d = 0 := by linarith
  rw [ha, hb, hd, he, hf]
  ring

/-- Homogeneous expansion of the pullback, including points at infinity. -/
private theorem pullback_quadratic (A : Frame) :
    ∃ a b c d e f, ∀ v : Fin 3 → ℝ, discForm (A.val.mulVec v) =
      quadratic a b c d e f (v 0) (v 1) (v 2) := by
  let B (i j : Fin 3) := A.val 2 i * A.val 2 j - A.val 0 i * A.val 0 j - A.val 1 i * A.val 1 j
  refine ⟨B 0 0, B 1 1, B 2 2, 2 * B 0 1, 2 * B 0 2, 2 * B 1 2, fun v => ?_⟩
  simp only [discForm, quadratic, B, mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem conic_similarity (A : Frame)
    (h : ∀ ξ : ℂ, ‖ξ‖ = 1 → discForm (A.val.mulVec (complexAffineLift ξ)) = 0)
    {z : ℂ} (hz : z ∈ ball 0 1)
    (hp : 0 < discForm (A.val.mulVec (complexAffineLift z))) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, discForm (A.val.mulVec v) = c * discForm v := by
  obtain ⟨a, b, c, d, e, f, hq⟩ := pullback_quadratic A
  have hc (x y : ℝ) (hxy : x^2 + y^2 = 1) : quadratic a b c d e f x y 1 = 0 := by
    have hn : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      change x * x + y * y = 1
      nlinarith
    have hv := h ⟨x, y⟩ (by nlinarith [norm_nonneg (⟨x, y⟩ : ℂ)])
    rw [hq] at hv
    exact hv
  have he (v : Fin 3 → ℝ) : discForm (A.val.mulVec v) = c * discForm v :=
    (hq v).trans (conic_unique a b c d e f hc _ _ _)
  rw [he, mul_pos_iff_of_pos_right ((discForm_positive z).mpr hz)] at hp
  exact ⟨c, hp, he⟩

private theorem positive_chart {v : Fin 3 → ℝ} (h : 0 < discForm v) :
    ∃ z ∈ ball (0 : ℂ) 1, ∃ t : ℝ, t ≠ 0 ∧ v = t • complexAffineLift z := by
  have hn : v 2 ≠ 0 := by
    intro hzero
    rw [discForm, hzero] at h
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  let z : ℂ := ⟨v 0 / v 2, v 1 / v 2⟩
  have he : v = v 2 • complexAffineLift z := by
    funext i
    fin_cases i
    · exact (mul_div_cancel₀ _ hn).symm
    · exact (mul_div_cancel₀ _ hn).symm
    · exact (mul_one _).symm
  refine ⟨z, (discForm_positive z).mp ?_, v 2, hn, he⟩
  rw [he, discForm_smul, mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hn)] at h
  exact h

theorem isometry_of_conic (A : Frame)
    (h : ∀ ξ : ℂ, ‖ξ‖ = 1 → discForm (A.val.mulVec (complexAffineLift ξ)) = 0)
    {z : ℂ} (hz : z ∈ ball 0 1)
    (hp : 0 < discForm (A.val.mulVec (complexAffineLift z))) :
    ∃ e : ℍ ≃ᵢ ℍ, ∀ u, halfPlaneKleinCoordinate (e u) =
      projectiveAffineImage A.val (halfPlaneKleinCoordinate u) := by
  obtain ⟨c, hc, he⟩ := conic_similarity A h hz hp
  have hf (x : ℂ) (hx : x ∈ ball 0 1) := (discForm_image A x).mp
    (show 0 < discForm (A.val.mulVec (complexAffineLift x)) by
      rw [he]
      exact mul_pos hc ((discForm_positive x).mpr hx))
  apply exists_halfPlane_isometryEquiv_of_projectiveAffineImage A (fun x hx => (hf x hx).1)
    (fun {x} hx => (hf x hx).2)
  intro y hy
  let v := A⁻¹.val.mulVec (complexAffineLift y)
  have hv : A.val.mulVec v = complexAffineLift y := by
    change A.val.mulVec (A⁻¹.val.mulVec _) = _
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  have hpv : 0 < discForm v := by
    have hpos := (discForm_positive y).mpr hy
    rwa [← hv, he, mul_pos_iff_of_pos_left hc] at hpos
  obtain ⟨x, hx, t, ht, hxt⟩ := positive_chart hpv
  rw [hxt, Matrix.mulVec_smul] at hv
  have heq : A.val.mulVec (complexAffineLift x) = t⁻¹ • complexAffineLift y := by
    rw [← hv, inv_smul_smul₀ ht]
  exact ⟨x, hx, (projectiveAffineImage_eq_of_mulVec A.val (inv_ne_zero ht) heq).2⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
