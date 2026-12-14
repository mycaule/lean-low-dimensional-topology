module

public import LowDimensionalTopology.Geometry.DiscreteGroups.Action.PingPongOrdinaryEndpoints
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularPairQuotientReflection
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.Disk.Geodesic
public import Mathlib.Tactic.Linarith

/-! The literal annular mirrors on the whole compactified complex plane.
The closed caps include their ideal boundary and the outside cap includes infinity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped OnePoint UpperHalfPlane ComplexConjugate Pointwise

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Mobius

/-- The genuine global reflection, with the original native mirror as restriction. -/
def HalfPlaneLine.globalReflection (L : HalfPlaneLine) : complexGeneralMobiusGroup :=
  ⟨euclideanToComplexHom L.realReflection,
    ⟨L.realReflection, L.realReflection_isReflection.mem_generalMobiusGroup, rfl⟩⟩

theorem HalfPlaneLine.globalReflection_native (L : HalfPlaneLine) (z : ℍ) :
    L.globalReflection • ((z : ℂ) : ExtendedComplex) =
      ((L.reflection z : ℂ) : ExtendedComplex) := L.realReflection_coe z

theorem HalfPlaneLine.globalReflection_sq (L : HalfPlaneLine) :
    L.globalReflection * L.globalReflection = 1 := by
  apply Subtype.ext
  change euclideanToComplexHom L.realReflection * euclideanToComplexHom L.realReflection = 1
  rw [← map_mul]
  have hs : L.realReflection * L.realReflection = 1 := by
    nth_rw 1 [← L.realReflection_isReflection.inv_eq]
    exact inv_mul_cancel _
  rw [hs, map_one]

theorem HalfPlaneLine.globalReflection_eq_extension (L : HalfPlaneLine) :
    L.globalReflection = nativeHalfPlaneExtension (halfPlaneLineReflectionIsometry L) := by
  exact Subtype.ext (Fuchsian.nativeHalfPlaneExtension_reflection L).symm

theorem generalMobiusBoundary_continuous (g : complexGeneralMobiusGroup) :
    Continuous (fun z : ExtendedComplex => g • z) := by
  obtain ⟨f, _hf, hf⟩ := g.property
  change Continuous (g.val : ExtendedComplex → ExtendedComplex)
  rw [← hf]
  exact extendedComplexEuclideanHomeomorph.symm.continuous.comp
    (f.continuous.comp extendedComplexEuclideanHomeomorph.continuous)

instance generalMobiusBoundaryContinuousConstSMul :
    ContinuousConstSMul complexGeneralMobiusGroup ExtendedComplex :=
  ⟨generalMobiusBoundary_continuous⟩

/-- The entire finite closed disc, viewed in the original one-point compactification. -/
def idealMirrorClosedBall (c : ℂ) (r : ℝ) : Set ExtendedComplex :=
  ((↑) : ℂ → ExtendedComplex) '' Metric.closedBall c r

/-- The closed outside disc, including infinity. -/
def idealMirrorClosedOutside (r : ℝ) : Set ExtendedComplex :=
  (((↑) : ℂ → ExtendedComplex) '' Metric.ball 0 r)ᶜ

@[simp] theorem mem_idealMirrorClosedBall (c z : ℂ) (r : ℝ) :
    (z : ExtendedComplex) ∈ idealMirrorClosedBall c r ↔ ‖z - c‖ ≤ r := by
  simp [idealMirrorClosedBall, Metric.mem_closedBall, dist_eq_norm]

@[simp] theorem infty_notMem_idealMirrorClosedBall (c : ℂ) (r : ℝ) :
    (∞ : ExtendedComplex) ∉ idealMirrorClosedBall c r := by
  simp [idealMirrorClosedBall]

@[simp] theorem mem_idealMirrorClosedOutside (z : ℂ) (r : ℝ) :
    (z : ExtendedComplex) ∈ idealMirrorClosedOutside r ↔ r ≤ ‖z‖ := by
  simp [idealMirrorClosedOutside, Metric.mem_ball, dist_eq_norm, not_lt]

@[simp] theorem infty_mem_idealMirrorClosedOutside (r : ℝ) :
    (∞ : ExtendedComplex) ∈ idealMirrorClosedOutside r := by
  simp [idealMirrorClosedOutside]

theorem isClosed_idealMirrorClosedBall (c : ℂ) (r : ℝ) :
    IsClosed (idealMirrorClosedBall c r) :=
  ((isCompact_closedBall c r).image OnePoint.continuous_coe).isClosed

theorem isClosed_idealMirrorClosedOutside (r : ℝ) :
    IsClosed (idealMirrorClosedOutside r) :=
  (OnePoint.isOpenMap_coe _ Metric.isOpen_ball).isClosed_compl

theorem circle_globalReflection_infty (c r : ℝ) (hr : 0 < r) :
    (HalfPlaneLine.circle c r hr).globalReflection • (∞ : ExtendedComplex) =
      ((c : ℂ) : ExtendedComplex) := by
  change extendedComplexEuclideanHomeomorph.symm
    (Inversive.sphereInversionHomeomorph (complexPlaneCoordinates (c : ℂ)) r hr.ne'
      (extendedComplexEuclideanHomeomorph ∞)) = _
  rw [extendedComplexEuclideanHomeomorph_infty,
    Inversive.sphereInversionHomeomorph_apply, Inversive.sphereInversion_infty,
    complexEuclidean_symm_coe]
  simp

theorem circle_globalReflection_center (c r : ℝ) (hr : 0 < r) :
    (HalfPlaneLine.circle c r hr).globalReflection • ((c : ℂ) : ExtendedComplex) = ∞ := by
  change extendedComplexEuclideanHomeomorph.symm
    (Inversive.sphereInversionHomeomorph (complexPlaneCoordinates (c : ℂ)) r hr.ne'
      (extendedComplexEuclideanHomeomorph ((c : ℂ) : ExtendedComplex))) = _
  rw [extendedComplexEuclideanHomeomorph_coe,
    Inversive.sphereInversionHomeomorph_apply, Inversive.sphereInversion_center,
    complexEuclidean_symm_infty]

theorem circle_globalReflection_coe (c r : ℝ) (hr : 0 < r) (z : ℂ) (hz : z ≠ c) :
    (HalfPlaneLine.circle c r hr).globalReflection • (z : ExtendedComplex) =
      (((c : ℂ) + (r : ℂ) ^ 2 / conj (z - c) : ℂ) : ExtendedComplex) := by
  have he : complexPlaneCoordinates z ≠ complexPlaneCoordinates (c : ℂ) :=
    complexPlaneCoordinates.injective.ne hz
  change extendedComplexEuclideanHomeomorph.symm
    (Inversive.sphereInversionHomeomorph (complexPlaneCoordinates (c : ℂ)) r hr.ne'
      (extendedComplexEuclideanHomeomorph (z : ExtendedComplex))) = _
  rw [extendedComplexEuclideanHomeomorph_coe, Inversive.sphereInversionHomeomorph_apply,
    Inversive.sphereInversion_coe _ _ he, complexEuclidean_symm_coe,
    ReflectionBridge.inversion_complex_formula (c : ℂ) z r hz]

theorem circle_globalReflection_radius (c r : ℝ) (hr : 0 < r) (z : ℂ) :
    ‖((c : ℂ) + (r : ℂ) ^ 2 / conj (z - c)) - c‖ = r ^ 2 / ‖z - c‖ := by
  rw [add_sub_cancel_left, norm_div, norm_pow, Complex.norm_conj,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

theorem circle_globalReflection_outside_to_inside (c r : ℝ) (hr : 0 < r) :
    (HalfPlaneLine.circle c r hr).globalReflection • (idealMirrorClosedBall c r)ᶜ ⊆
      idealMirrorClosedBall c r := by
  rintro _ ⟨z, hz, rfl⟩
  induction z using OnePoint.rec with
  | infty =>
    dsimp only
    rw [circle_globalReflection_infty, mem_idealMirrorClosedBall]
    simpa using hr.le
  | coe z =>
    dsimp only
    have hrad : r < ‖z - c‖ := lt_of_not_ge
      (by simpa only [mem_compl_iff, mem_idealMirrorClosedBall] using hz)
    have hpos : 0 < ‖z - c‖ := hr.trans hrad
    have hne : z ≠ c := sub_ne_zero.mp (norm_pos_iff.mp hpos)
    rw [circle_globalReflection_coe c r hr z hne, mem_idealMirrorClosedBall,
      circle_globalReflection_radius c r hr z]
    apply (div_le_iff₀ hpos).mpr
    nlinarith

theorem circle_globalReflection_inside_to_outside (r : ℝ) (hr : 0 < r) :
    (HalfPlaneLine.circle 0 r hr).globalReflection • (idealMirrorClosedOutside r)ᶜ ⊆
      idealMirrorClosedOutside r := by
  rintro _ ⟨z, hz, rfl⟩
  induction z using OnePoint.rec with
  | infty => exact False.elim (hz (infty_mem_idealMirrorClosedOutside r))
  | coe z =>
    dsimp only
    by_cases hne : z = 0
    · subst z
      rw [show (0 : ℂ) = (0 : ℝ) from rfl, circle_globalReflection_center]
      exact infty_mem_idealMirrorClosedOutside r
    · have hrad : ‖z‖ < r := lt_of_not_ge
        (by simpa only [mem_compl_iff, mem_idealMirrorClosedOutside] using hz)
      have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hne
      rw [circle_globalReflection_coe 0 r hr z (by simpa using hne),
        mem_idealMirrorClosedOutside]
      have he := circle_globalReflection_radius 0 r hr z
      simp only [Complex.ofReal_zero, sub_zero] at he
      simp only [Complex.ofReal_zero, sub_zero]
      rw [he]
      apply (le_div_iff₀ hpos).mpr
      nlinarith

/-- The three original closed mirror caps, in the original mirror order. -/
def annularIdealMirrorCaps (E r x : ℝ) : Fin 3 → Set ExtendedComplex :=
  ![idealMirrorClosedBall 0 1, idealMirrorClosedOutside E, idealMirrorClosedBall x r]

theorem annularIdealMirrorCaps_isClosed (E r x : ℝ) (i : Fin 3) :
    IsClosed (annularIdealMirrorCaps E r x i) := by
  fin_cases i
  · exact isClosed_idealMirrorClosedBall 0 1
  · exact isClosed_idealMirrorClosedOutside E
  · exact isClosed_idealMirrorClosedBall x r

theorem idealMirrorClosedBall_disjoint_closedOutside (c : ℂ) (r E : ℝ)
    (hsep : ‖c‖ + r < E) :
    Disjoint (idealMirrorClosedBall c r) (idealMirrorClosedOutside E) := by
  apply disjoint_left.mpr
  rintro z ⟨w, hw, rfl⟩ hz
  have hrad : ‖w - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  have hout : E ≤ ‖w‖ := (mem_idealMirrorClosedOutside w E).mp hz
  have ht : ‖w‖ ≤ ‖w - c‖ + ‖c‖ := by
    simpa only [sub_add_cancel] using norm_add_le (w - c) c
  linarith

theorem annularIdealMirrorCaps_pairwise_disjoint (E r x : ℝ)
    (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E) :
    Pairwise fun i j => Disjoint (annularIdealMirrorCaps E r x i)
      (annularIdealMirrorCaps E r x j) := by
  have hx : 0 ≤ x := by linarith
  have h01 : Disjoint (idealMirrorClosedBall 0 1) (idealMirrorClosedOutside E) :=
    idealMirrorClosedBall_disjoint_closedOutside 0 1 E (by simpa using hE)
  have h21 : Disjoint (idealMirrorClosedBall x r) (idealMirrorClosedOutside E) :=
    idealMirrorClosedBall_disjoint_closedOutside x r E
      (by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx] using hout)
  have h02 : Disjoint (idealMirrorClosedBall 0 1) (idealMirrorClosedBall x r) := by
    apply disjoint_left.mpr
    rintro z ⟨w, hw, rfl⟩ hz
    have h0 : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have h2 : ‖w - x‖ ≤ r := (mem_idealMirrorClosedBall x w r).mp hz
    have ht := norm_add_le ((x : ℂ) - w) w
    rw [sub_add_cancel, norm_sub_rev, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hx] at ht
    linarith
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h01
  · exact h02
  · exact h01.symm
  · exact (hij rfl).elim
  · exact h21.symm
  · exact h02.symm
  · exact h21
  · exact (hij rfl).elim

theorem annularIdealMirrorCaps_reflection_compl (E r x : ℝ) (hE : 0 < E)
    (hr : 0 < r) (i : Fin 3) :
    (annularPairReflectionMirrors E r x hE hr i).globalReflection •
      (annularIdealMirrorCaps E r x i)ᶜ ⊆ annularIdealMirrorCaps E r x i := by
  fin_cases i
  · exact circle_globalReflection_outside_to_inside 0 1 zero_lt_one
  · exact circle_globalReflection_inside_to_outside E hE
  · exact circle_globalReflection_outside_to_inside x r hr

theorem annularIdealMirrorCaps_reflection_cross (E r x : ℝ)
    (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E) :
    Pairwise fun i j =>
      (annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr i).globalReflection •
        annularIdealMirrorCaps E r x j ⊆ annularIdealMirrorCaps E r x i := by
  intro i j hij
  rintro _ ⟨z, hz, rfl⟩
  apply annularIdealMirrorCaps_reflection_compl E r x (zero_lt_one.trans hE) hr i
  refine smul_mem_smul_set ?_
  exact fun hc => disjoint_left.mp
    (annularIdealMirrorCaps_pairwise_disjoint E r x hE hr hin hout hij) hc hz

end LowDimensionalTopology.Geometry.Hyperbolic
