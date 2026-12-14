/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.SensePreservingLocalWinding
public import LowDimensionalTopology.External.TauCeti.Topology.Homotopy.Isotopy.Basic

/-! Ambient isotopies preserve positive local winding. The proof uses the
credited LiZhongQC log-lift homotopy theorem and TauCeti ambient isotopies.
No smoothness or homological identification is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Metric Topology
open scoped Real unitInterval

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis
open LiZhongQC TauCeti

/-- Every actual plane ambient isotopy from the identity ends in a map
with positive local winding at every point. The centre moves with the loop. -/
theorem hasPositiveLocalWindingAt_ambientIsotopy
    (Φ : AmbientIsotopy ℂ) (p : ℂ) : HasPositiveLocalWindingAt Φ.final p := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro ρ hρ _ L hL hLe
  let H : ℝ → ℝ → ℂ := fun s t =>
    Φ.toContinuousMap (projIcc 0 1 zero_le_one s,
      p + ρ * Complex.exp (2 * π * Complex.I * t)) -
    Φ.toContinuousMap (projIcc 0 1 zero_le_one s, p)
  have hHc : ContinuousOn (Function.uncurry H) (Icc 0 1 ×ˢ Icc 0 1) := by
    have hp : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
    exact (by dsimp [H]; fun_prop : Continuous (Function.uncurry H)).continuousOn
  have hper : ∀ s ∈ Icc (0 : ℝ) 1, H s 1 = H s 0 := by
    intro s _
    simp [H]
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, H s t ≠ 0 := by
    intro s _ t _ he
    have hi := (Φ.homeomorph (projIcc 0 1 zero_le_one s)).injective
    have he' : p + ρ * Complex.exp (2 * π * Complex.I * t) = p :=
      hi (by simpa only [Φ.homeomorph_apply] using sub_eq_zero.mp he)
    have hn : (ρ : ℂ) * Complex.exp (2 * π * Complex.I * t) = 0 := add_left_cancel (he'.trans (add_zero p).symm)
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _)) hn
  let L₀ : ℝ → ℂ := fun t => Real.log ρ + 2 * π * Complex.I * t
  have hL₀ : ContinuousOn L₀ (Icc 0 1) := by fun_prop
  have hL₀e : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L₀ t) = H 0 t - 0 := by
    intro t _
    have hh : H 0 t = ρ * Complex.exp (2 * π * Complex.I * t) := by simp [H]
    rw [hh, sub_zero]
    dsimp only [L₀]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ]
  have hp1 : projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) := by ext; simp
  have heq := lift_change_eq_of_homotopy hHc hper hne hL₀ hL hL₀e (by
    intro t ht
    simpa only [H, hp1, Φ.final_apply, sub_zero] using hLe t ht)
  rw [← heq]
  simp [L₀]

/-- The final plane homeomorphism of an ambient isotopy preserves the
positive quadrilateral order used by the quasiconformal source. -/
theorem isSensePreserving_ambientIsotopy (Φ : AmbientIsotopy ℂ) :
    IsSensePreserving Φ.final Set.univ := by
  apply isSensePreserving_of_positiveLocalWinding isOpen_univ Φ.final.continuous.continuousOn
  · intro x _ y _ hxy
    apply Φ.finalHomeomorph.injective
    simpa only [Φ.finalHomeomorph_apply] using hxy
  · intro p _
    exact hasPositiveLocalWindingAt_ambientIsotopy Φ p

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
