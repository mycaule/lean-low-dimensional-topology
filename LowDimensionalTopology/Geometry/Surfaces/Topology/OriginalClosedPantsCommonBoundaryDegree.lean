/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.OriginalClosedPantsBoundaryDegrees
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsOuterPeripheral
import all LowDimensionalTopology.Geometry.Surfaces.Topology.PairOfPantsOuterPeripheral

/-! Two actual winding maps on the original closed planar pants compute
all three actual boundary degrees. Consequently every literal labelled
boundary square has one common degree/sign, with no degree hypothesis. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology ContinuousMap
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces

def pantsClosedLeftDirection : C(pantsClosedPlanarRegion, Circle) := by
  have hn (z : pantsClosedPlanarRegion) : z.val + 1 ≠ 0 := by
    intro h
    have hh := z.property.2.1
    rw [h, norm_zero] at hh
    norm_num at hh
  exact ⟨fun z => complexDirection (z.val + 1) (hn z),
    complexDirection_continuous _ (by fun_prop) hn⟩

def pantsClosedRightDirection : C(pantsClosedPlanarRegion, Circle) := by
  have hn (z : pantsClosedPlanarRegion) : -z.val + 1 ≠ 0 := by
    intro h
    have he : z.val - 1 = 0 := by linear_combination -h
    have hh := z.property.2.2
    rw [he, norm_zero] at hh
    norm_num at hh
  exact ⟨fun z => complexDirection (-z.val + 1) (hn z),
    complexDirection_continuous _ (by fun_prop) hn⟩

private theorem direction_two_sub_degree_zero
    (f : C(Circle, Circle))
    (hf : ∀ v, (f v : ℂ) = ‖(2 : ℂ) - ((1 : ℝ) / 2) • (v : ℂ)‖⁻¹ •
      ((2 : ℂ) - ((1 : ℝ) / 2) • (v : ℂ))) : f.circleDegree = 0 := by
  have hn (s : I) (v : Circle) : (2 : ℂ) - ((s : ℝ) / 2) • (v : ℂ) ≠ 0 := by
    intro he
    have he' : (2 : ℂ) = ((s : ℝ) / 2) • (v : ℂ) := sub_eq_zero.mp he
    have hh := congrArg norm he'
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg s.property.1 (by norm_num)),
      v.norm_coe, mul_one] at hh
    norm_num at hh
    linarith [s.property.2]
  let H : C(I × Circle, Circle) :=
    ⟨fun sv => complexDirection ((2 : ℂ) - ((sv.1 : ℝ) / 2) • (sv.2 : ℂ)) (hn sv.1 sv.2),
      complexDirection_continuous (fun sv : I × Circle =>
        (2 : ℂ) - ((sv.1 : ℝ) / 2) • (sv.2 : ℂ)) (by fun_prop) (fun sv => hn sv.1 sv.2)⟩
  have hd : (ContinuousMap.const Circle (1 : Circle)).circleDegree = f.circleDegree := by
    rw [circleDegree_def, circleDegree_def]
    apply Circle.degree_eq_of_homotopy _ _
      (H.comp ⟨fun st : I × I => (st.1, Circle.expLoop st.2), by fun_prop⟩)
    · intro t
      apply Subtype.ext
      change ‖(2 : ℂ) - ((0 : ℝ) / 2) • (Circle.expLoop t : ℂ)‖⁻¹ •
        ((2 : ℂ) - ((0 : ℝ) / 2) • (Circle.expLoop t : ℂ)) = 1
      norm_num
    · intro t
      apply Subtype.ext
      exact (hf _).symm
    · intro s
      change H (s, Circle.expLoop 0) = H (s, Circle.expLoop 1)
      rw [Circle.expLoop.source, Circle.expLoop.target]
  simpa using hd.symm

theorem pantsClosedLeftDirection_clock_degrees :
    (pantsClosedLeftDirection.comp (pantsBoundaryClock 0)).circleDegree = 1 ∧
    (pantsClosedLeftDirection.comp (pantsBoundaryClock 1)).circleDegree = 1 ∧
    (pantsClosedLeftDirection.comp (pantsBoundaryClock 2)).circleDegree = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · let u : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
    obtain ⟨d, hd, hdeg⟩ := circle_direction_translated_loop_degree_one
      (2 : ℝ) (1 : ℂ) u (by norm_num)
    rw [circleDegree_def]
    refine (Circle.degree_congr _ (Circle.expLoop.map d.continuous) (fun t => ?_)).trans hdeg
    apply Subtype.ext
    change ‖(2 : ℝ) • (Complex.I * (Circle.expLoop t : ℂ)) + 1‖⁻¹ •
      ((2 : ℝ) • (Complex.I * (Circle.expLoop t : ℂ)) + 1) = (d (Circle.expLoop t) : ℂ)
    rw [hd]
    rfl
  · have heq : pantsClosedLeftDirection.comp (pantsBoundaryClock 1) = ContinuousMap.id Circle := by
      apply ContinuousMap.ext
      intro v
      apply Subtype.ext
      change ‖(-1 : ℂ) + ((1 : ℝ) / 2) • (v : ℂ) + 1‖⁻¹ •
        ((-1 : ℂ) + ((1 : ℝ) / 2) • (v : ℂ) + 1) = (v : ℂ)
      have hz : (-1 : ℂ) + ((1 : ℝ) / 2) • (v : ℂ) + 1 = ((1 : ℝ) / 2) • (v : ℂ) := by abel
      rw [hz, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        v.norm_coe, mul_one, smul_smul]
      norm_num
    rw [heq, circleDegree_id]
  · apply direction_two_sub_degree_zero
    intro v
    change ‖(1 : ℂ) - ((1 : ℝ) / 2) • (v : ℂ) + 1‖⁻¹ •
      ((1 : ℂ) - ((1 : ℝ) / 2) • (v : ℂ) + 1) = _
    have he : (1 : ℂ) - ((1 : ℝ) / 2) • (v : ℂ) + 1 =
        (2 : ℂ) - ((1 : ℝ) / 2) • (v : ℂ) := by
      simp only [Complex.real_smul]
      ring
    rw [he]

theorem pantsClosedRightDirection_clock_degrees :
    (pantsClosedRightDirection.comp (pantsBoundaryClock 0)).circleDegree = 1 ∧
    (pantsClosedRightDirection.comp (pantsBoundaryClock 1)).circleDegree = 0 ∧
    (pantsClosedRightDirection.comp (pantsBoundaryClock 2)).circleDegree = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · let u : Circle := ⟨-Complex.I, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, Complex.norm_I])⟩
    obtain ⟨d, hd, hdeg⟩ := circle_direction_translated_loop_degree_one
      (2 : ℝ) (1 : ℂ) u (by norm_num)
    rw [circleDegree_def]
    refine (Circle.degree_congr _ (Circle.expLoop.map d.continuous) (fun t => ?_)).trans hdeg
    apply Subtype.ext
    change ‖-((2 : ℝ) • (Complex.I * (Circle.expLoop t : ℂ))) + 1‖⁻¹ •
      (-((2 : ℝ) • (Complex.I * (Circle.expLoop t : ℂ))) + 1) = (d (Circle.expLoop t) : ℂ)
    rw [hd]
    change _ = ‖(2 : ℝ) • (-Complex.I * (Circle.expLoop t : ℂ)) + 1‖⁻¹ •
      ((2 : ℝ) • (-Complex.I * (Circle.expLoop t : ℂ)) + 1)
    rw [neg_mul, smul_neg]
  · apply direction_two_sub_degree_zero
    intro v
    change ‖-((-1 : ℂ) + ((1 : ℝ) / 2) • (v : ℂ)) + 1‖⁻¹ •
      (-((-1 : ℂ) + ((1 : ℝ) / 2) • (v : ℂ)) + 1) = _
    have he : -((-1 : ℂ) + ((1 : ℝ) / 2) • (v : ℂ)) + 1 =
        (2 : ℂ) - ((1 : ℝ) / 2) • (v : ℂ) := by
      simp only [Complex.real_smul]
      ring
    rw [he]
  · have heq : pantsClosedRightDirection.comp (pantsBoundaryClock 2) = ContinuousMap.id Circle := by
      apply ContinuousMap.ext
      intro v
      apply Subtype.ext
      change ‖-((1 : ℂ) - ((1 : ℝ) / 2) • (v : ℂ)) + 1‖⁻¹ •
        (-((1 : ℂ) - ((1 : ℝ) / 2) • (v : ℂ)) + 1) = (v : ℂ)
      have hz : -((1 : ℂ) - ((1 : ℝ) / 2) • (v : ℂ)) + 1 = ((1 : ℝ) / 2) • (v : ℂ) := by abel
      rw [hz, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        v.norm_coe, mul_one, smul_smul]
      norm_num
    rw [heq, circleDegree_id]

/-- A literal continuous labelled boundary square forces all three
circle degrees to be the same. The degree equality is proved from the
actual closed-pants winding relation, not put into the square data. -/
theorem pantsClosed_labelled_boundary_degrees_equal
    (F : C(pantsClosedPlanarRegion, pantsClosedPlanarRegion))
    (h : Fin 3 → C(Circle, Circle))
    (hsquare : ∀ i v, F (pantsBoundaryClock i v) = pantsBoundaryClock i (h i v)) :
    ∀ i, (h i).circleDegree = (h 0).circleDegree := by
  have hmap (d : C(pantsClosedPlanarRegion, Circle)) (i : Fin 3) :
      (d.comp F).comp (pantsBoundaryClock i) =
        (d.comp (pantsBoundaryClock i)).comp (h i) := by
    apply ContinuousMap.ext
    intro v
    exact congrArg d (hsquare i v)
  have hleft := pantsClosed_boundary_degree_relation (pantsClosedLeftDirection.comp F)
  have hright := pantsClosed_boundary_degree_relation (pantsClosedRightDirection.comp F)
  simp only [hmap, circleDegree_comp, pantsClosedLeftDirection_clock_degrees.1,
    pantsClosedLeftDirection_clock_degrees.2.1, pantsClosedLeftDirection_clock_degrees.2.2,
    one_mul, zero_mul, add_zero] at hleft
  simp only [hmap, circleDegree_comp, pantsClosedRightDirection_clock_degrees.1,
    pantsClosedRightDirection_clock_degrees.2.1, pantsClosedRightDirection_clock_degrees.2.2,
    one_mul, zero_mul, zero_add] at hright
  intro i
  fin_cases i
  · rfl
  · exact hleft.symm
  · exact hright.symm

/-- The actual three induced circle homeomorphisms have one common sign. -/
theorem pantsClosed_labelled_boundary_orientation_equal
    (F : C(pantsClosedPlanarRegion, pantsClosedPlanarRegion))
    (h : Fin 3 → Circle ≃ₜ Circle)
    (hsquare : ∀ i v, F (pantsBoundaryClock i v) = pantsBoundaryClock i (h i v)) :
    ∀ i, Homeomorph.circleOrientationHom (h i) = Homeomorph.circleOrientationHom (h 0) := by
  intro i
  apply Units.ext
  simpa only [Homeomorph.val_circleOrientationHom] using
    pantsClosed_labelled_boundary_degrees_equal F (fun i => (h i : C(Circle, Circle))) hsquare i

end LowDimensionalTopology.Geometry.Surfaces
