module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularPairQuotientReflection
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.NativeLineDisjointOfInversiveProduct
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.Pencils.NativeHyperbolicPencils

/-! The given numerical annular mirrors have actual common perpendiculars. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic

variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "S" => annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr

include hin hout

/-- Strict annular placement separates all three given mirrors, including
their ideal ends. -/
theorem annularPairReflectionMirrors_hDisjoint :
    (S 0).HDisjoint (S 1) ∧ (S 0).HDisjoint (S 2) ∧
      (S 1).HDisjoint (S 2) := by
  have hE0 : 0 < E := zero_lt_one.trans hE
  have hx : 0 < x := (add_pos zero_lt_one hr).trans hin
  have hp02 : (S 0).normalPairing (S 2) = (1 + r ^ 2 - x ^ 2) / (2 * r) := by
    change (HalfPlaneLine.circle 0 1 zero_lt_one).normalPairing
      (HalfPlaneLine.circle x r hr) = _
    simp only [HalfPlaneLine.normalPairing, HalfPlaneLine.incenterNormal,
      HalfPlaneLine.incenterOffset,
      LowDimensionalTopology.Geometry.Euclidean.complex_real_inner_coordinates]
    field_simp [hr.ne']
    ring
  have hp12 : (S 1).normalPairing (S 2) =
      (E ^ 2 + r ^ 2 - x ^ 2) / (2 * E * r) := by
    change (HalfPlaneLine.circle 0 E hE0).normalPairing
      (HalfPlaneLine.circle x r hr) = _
    simp only [HalfPlaneLine.normalPairing, HalfPlaneLine.incenterNormal,
      HalfPlaneLine.incenterOffset,
      LowDimensionalTopology.Geometry.Euclidean.complex_real_inner_coordinates]
    field_simp [hE0.ne', hr.ne']
    ring
  have hs02 : (1 + r) ^ 2 < x ^ 2 :=
    (sq_lt_sq₀ (by positivity) hx.le).mpr hin
  have hs12 : x ^ 2 < (E - r) ^ 2 :=
    (sq_lt_sq₀ hx.le (by linarith)).mpr (by linarith)
  have hn02 : (S 0).normalPairing (S 2) < -1 := by
    rw [hp02]
    apply (div_lt_iff₀ (by positivity : 0 < 2 * r)).mpr
    nlinarith only [hs02]
  have hn12 : 1 < (S 1).normalPairing (S 2) := by
    rw [hp12]
    apply (lt_div_iff₀ (by positivity : 0 < 2 * E * r)).mpr
    nlinarith only [hs12]
  refine ⟨concentric_lines_hDisjoint 1 E zero_lt_one hE0 hE.ne, ?_, ?_⟩
  · apply (S 0).hDisjoint_of_one_lt_abs_normalPairing (S 2)
    rw [abs_of_neg (lt_trans hn02 (by norm_num))]
    linarith
  · apply (S 1).hDisjoint_of_one_lt_abs_normalPairing (S 2)
    rw [abs_of_pos (zero_lt_one.trans hn12)]
    exact hn12

/-- The same given mirrors admit three actual perpendiculars and their six
literal feet. No new annular parameters or boundary recognition are chosen. -/
theorem annularPairReflectionMirrors_exists_sixFeet :
    ∃ (K12 K23 K31 : HalfPlaneLine) (p12 p21 p23 p32 p31 p13 : ℍ),
      (S 0).OrthogonalAt K12 p12 ∧ (S 1).OrthogonalAt K12 p21 ∧
      (S 1).OrthogonalAt K23 p23 ∧ (S 2).OrthogonalAt K23 p32 ∧
      (S 2).OrthogonalAt K31 p31 ∧ (S 0).OrthogonalAt K31 p13 := by
  obtain ⟨hd01, hd02, hd12⟩ :=
    annularPairReflectionMirrors_hDisjoint E r x hE hr hin hout
  obtain ⟨K12, ⟨⟨p12, h12⟩, ⟨p21, h21⟩⟩, _⟩ :=
    (S 0).existsUnique_commonOrthogonal (S 1) hd01
  obtain ⟨K23, ⟨⟨p23, h23⟩, ⟨p32, h32⟩⟩, _⟩ :=
    (S 1).existsUnique_commonOrthogonal (S 2) hd12
  obtain ⟨K31, ⟨⟨p13, h13⟩, ⟨p31, h31⟩⟩, _⟩ :=
    (S 0).existsUnique_commonOrthogonal (S 2) hd02
  exact ⟨K12, K23, K31, p12, p21, p23, p32, p31, p13,
    h12, h21, h23, h32, h31, h13⟩

end LowDimensionalTopology.Geometry.Hyperbolic
