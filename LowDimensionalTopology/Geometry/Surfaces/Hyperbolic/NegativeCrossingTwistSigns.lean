module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CrossingClockNormalization
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CoherentDisjointAxisProduct

/-! Negative physical angular time gives positive matrices in the same
oriented clock normalization. This retains the actual bank direction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

theorem axisTwistMatrix_neg_inverse (Q : Deck) (v t : ℝ) :
    axisTwistMatrix Q v (-t) = (axisTwistMatrix Q v t)⁻¹ := by
  have hi : hLogDilationSL (-(v * t)) = (hLogDilationSL (v * t))⁻¹ := by
    simpa only [Int.cast_neg, Int.cast_one, neg_one_mul, zpow_neg_one] using
      (hLogDilationSL_zpow (v * t) (-1)).symm
  unfold axisTwistMatrix
  rw [mul_neg, hi]
  group

set_option backward.isDefEq.respectTransparency false in
theorem axisTwistMatrix_positive_of_negative_clock_time
    {γ : ℝ → ℍ} (Q : Deck) (c : ℝ)
    (hnorm : ∀ u, Q • γ u = imaginaryAxisParam (u + c))
    (B : Deck) (x : ℝ) (hx : γ x ∈ range (stripClock B))
    (hne : range γ ≠ range (stripClock B)) (t : ℝ) (ht : t < 0) :
    ∀ i j, 0 < (Q * axisTwistMatrix B (crossingSpeed γ B x) t * Q⁻¹) i j := by
  let W := Q * axisTwistMatrix B (crossingSpeed γ B x) (-t) * Q⁻¹
  have hs : 0 < W 0 0 ∧ 0 < W 1 1 ∧ W 0 1 < 0 ∧ W 1 0 < 0 :=
    axisTwistMatrix_signs_of_positive_clock_normalizer Q c hnorm B x hx hne (-t) (neg_pos.mpr ht)
  have he : Q * axisTwistMatrix B (crossingSpeed γ B x) t * Q⁻¹ = W⁻¹ := by
    have hi := axisTwistMatrix_neg_inverse B (crossingSpeed γ B x) (-t)
    rw [neg_neg] at hi
    rw [hi]
    dsimp only [W]
    group
  rw [he]
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] using hs.2.1
  · simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] using neg_pos.mpr hs.2.2.1
  · simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] using neg_pos.mpr hs.2.2.2
  · simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] using hs.1

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist

namespace LowDimensionalTopology.Geometry.Hyperbolic

theorem positive_product_entries
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : ∀ i j, 0 < A i j) (hB : ∀ i j, 0 < B i j) : ∀ i j, 0 < (A * B) i j := by
  intro i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  exact add_pos (mul_pos (hA i 0) (hB 0 j)) (mul_pos (hA i 1) (hB 1 j))

set_option backward.isDefEq.respectTransparency false in
theorem hHyperbolicAxis_meets_vertical_of_positive_entries
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : realSLMobius A ≠ 1) (htA : 4 < (Matrix.trace A.val) ^ 2)
    (hpos : ∀ i j, 0 < A i j) :
    ∃ p : ℍ, p ∈ (hHyperbolicAxis A hA htA).carrier ∧ p.re = 0 := by
  obtain ⟨c, r, hr, haxis, hc⟩ := hHyperbolicAxis_circle_containing_zero_of_positive_entries
    A hA htA (hpos 0 1) (hpos 1 0)
  obtain ⟨p, hp, hpre⟩ := circle_exists_point_real_part c r hr 0 (by simpa only [zero_sub, abs_neg] using hc)
  exact ⟨p, haxis ▸ hp, hpre⟩

end LowDimensionalTopology.Geometry.Hyperbolic
