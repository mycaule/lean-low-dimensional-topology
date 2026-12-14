module

public import LowDimensionalTopology.Geometry.Auxiliary.Topology.CircleHomeomorphHomotopy
public import LowDimensionalTopology.External.LiZhongQC.Lemmas.Winding
public import LowDimensionalTopology.External.TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

/-!
# Logarithmic increments of actual circle homeomorphisms

The existing circle-homotopy dichotomy and the existing homotopy invariance
of logarithmic increments preserve both possible orientations of the full
circle traversal.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis
open LowDimensionalTopology.Geometry.Surfaces
  LowDimensionalTopology.Geometry.Auxiliary.Topology

/-- Circle-valued homotopies preserve the logarithmic increment of their
actual full positive parameter traversal. -/
theorem circleHomotopic_logIncrement_eq
    {f g : C(Circle, Circle)} (h : f.Homotopic g)
    {L M : ℝ → ℂ} (hL : ContinuousOn L (Icc 0 1))
    (hM : ContinuousOn M (Icc 0 1))
    (hLe : ∀ t ∈ Icc (0 : ℝ) 1,
      Complex.exp (L t) = (f (Circle.exp (2 * Real.pi * t)) : ℂ))
    (hMe : ∀ t ∈ Icc (0 : ℝ) 1,
      Complex.exp (M t) = (g (Circle.exp (2 * Real.pi * t)) : ℂ)) :
    L 1 - L 0 = M 1 - M 0 := by
  obtain ⟨H⟩ := h
  let K : ℝ → ℝ → ℂ := fun s t =>
    (H (Set.projIcc 0 1 zero_le_one s, Circle.exp (2 * Real.pi * t)) : ℂ)
  have hK : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1) := by
    have hparam : Continuous (fun v : ℝ × ℝ =>
        (Set.projIcc 0 1 zero_le_one v.1, Circle.exp (2 * Real.pi * v.2))) :=
      (continuous_projIcc.comp continuous_fst).prodMk
        (Circle.exp.continuous.comp (continuous_const.mul continuous_snd))
    exact (continuous_subtype_val.comp (H.continuous.comp hparam)).continuousOn
  have hperiod (s : ℝ) (_hs : s ∈ Icc (0 : ℝ) 1) : K s 1 = K s 0 := by
    have hturn : Circle.exp (2 * Real.pi) = 1 := by simp
    simp only [K, mul_one, mul_zero, Circle.exp_zero, hturn]
  have hzero (s : ℝ) (_hs : s ∈ Icc (0 : ℝ) 1)
      (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) : K s t ≠ 0 := Circle.coe_ne_zero _
  have hproj0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) := by simp
  have hproj1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) := by simp
  apply LiZhongQC.lift_change_eq_of_homotopy hK hperiod hzero hL hM
  · intro t ht
    simpa only [K, hproj0, H.apply_zero, sub_zero] using hLe t ht
  · intro t ht
    simpa only [K, hproj1, H.apply_one, sub_zero] using hMe t ht

/-- Every actual circle homeomorphism has full logarithmic increment `2πi`
or `-2πi`; the orientation is retained explicitly. -/
theorem circleHomeomorph_logIncrement_eq_or_neg
    (e : Circle ≃ₜ Circle) {L : ℝ → ℂ}
    (hL : ContinuousOn L (Icc 0 1))
    (hLe : ∀ t ∈ Icc (0 : ℝ) 1,
      Complex.exp (L t) = (e (Circle.exp (2 * Real.pi * t)) : ℂ)) :
    L 1 - L 0 = 2 * Real.pi * Complex.I ∨
      L 1 - L 0 = -(2 * Real.pi * Complex.I) := by
  let M : ℝ → ℂ := fun t => ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I
  have hM : ContinuousOn M (Icc 0 1) := by unfold M; fun_prop
  have hMdiff : M 1 - M 0 = 2 * Real.pi * Complex.I := by
    simp [M]
  rcases circleHomeomorph_homotopic_id_or_reversal e with h | h
  · left
    have hEq := circleHomotopic_logIncrement_eq h hL hM hLe
      (fun t _ht => (Circle.coe_exp (2 * Real.pi * t)).symm)
    exact hEq.trans hMdiff
  · right
    have hEq := circleHomotopic_logIncrement_eq h hL hM.neg hLe
      (M := fun t => -M t) (fun t _ht => by
        change Complex.exp (-M t) = (((Circle.exp (2 * Real.pi * t))⁻¹ : Circle) : ℂ)
        rw [Complex.exp_neg, Circle.coe_inv, Circle.coe_exp])
    calc
      L 1 - L 0 = -M 1 - -M 0 := hEq
      _ = -(M 1 - M 0) := by ring
      _ = -(2 * Real.pi * Complex.I) := congrArg Neg.neg hMdiff

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
