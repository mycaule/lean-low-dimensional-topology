/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.CanonicalFanLoopSides
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.CanonicalRadialFanCircle

/-! Positive local winding determines the right side between two actual
radial germs whose images run respectively downward and upward. The rays
have any ordered angular separation smaller than a full turn. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric Complex
open scoped Real

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis
open LiZhongQC

/-- An actual positive local embedding takes the sector from its lower
axis ray to its upper axis ray into the strict right side. The displayed
two-ray inverse-image condition is local, and no opposite-ray condition is used. -/
theorem positiveLocalWinding_radial_fan
    {f : ℂ → ℂ} {D : Set ℂ}
    (hf : HasPositiveLocalWindingAt f 0) (hD : IsOpen D) (h0D : (0 : ℂ) ∈ D)
    (hfc : ContinuousOn f D) (hfi : InjOn f D)
    (θ c : ℝ) (hc0 : 0 < c) (hc1 : c < 1)
    (R : ℝ) (hR : 0 < R)
    (haxis : ∀ z ∈ ball (0 : ℂ) R, (f z - f 0).re = 0 →
      (∃ r : ℝ, 0 ≤ r ∧ z = (r : ℂ) * Complex.exp (θ * Complex.I)) ∨
      (∃ r : ℝ, 0 ≤ r ∧ z =
        (r : ℂ) * Complex.exp (((θ + 2 * Real.pi * c : ℝ) : ℂ) * Complex.I)))
    (hdown : ∀ ρ : ℝ, 0 < ρ → ρ < R →
      (f ((ρ : ℂ) * Complex.exp (θ * Complex.I)) - f 0).re = 0 ∧
        (f ((ρ : ℂ) * Complex.exp (θ * Complex.I)) - f 0).im < 0)
    (hup : ∀ ρ : ℝ, 0 < ρ → ρ < R →
      (f ((ρ : ℂ) * Complex.exp (((θ + 2 * Real.pi * c : ℝ) : ℂ) * Complex.I)) - f 0).re = 0 ∧
        0 < (f ((ρ : ℂ) * Complex.exp (((θ + 2 * Real.pi * c : ℝ) : ℂ) * Complex.I)) - f 0).im) :
    ∃ r > 0, ∀ ρ : ℝ, 0 < ρ → ρ < r →
      ∀ t ∈ Ioo (0 : ℝ) c, 0 < (f (radialFanCircle ρ θ t) - f 0).re := by
  obtain ⟨rF, hrF, hw⟩ := hf.rotatedCircle hD h0D hfc hfi
  obtain ⟨rD, hrD, hballD⟩ := Metric.isOpen_iff.mp hD 0 h0D
  refine ⟨min rF (min R rD), lt_min hrF (lt_min hR hrD), ?_⟩
  intro ρ hρ hρr
  have hρF : ρ < rF := hρr.trans_le (min_le_left _ _)
  have hρR : ρ < R := hρr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρD : ρ < rD := hρr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let γ : ℝ → ℂ := fun t => f (radialFanCircle ρ θ t) - f 0
  have hcircleD (t : ℝ) : radialFanCircle ρ θ t ∈ D := by
    apply hballD
    rw [mem_ball_zero_iff, radialFanCircle_norm hρ.le]
    exact hρD
  have hcircleR (t : ℝ) : radialFanCircle ρ θ t ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, radialFanCircle_norm hρ.le]
    exact hρR
  have hcircleNe (t : ℝ) : radialFanCircle ρ θ t ≠ 0 := by
    intro he
    have hn := radialFanCircle_norm hρ.le θ t
    rw [he, norm_zero] at hn
    exact hρ.ne' hn.symm
  have hγ : ContinuousOn γ (Icc 0 1) := by
    have hcir : Continuous (radialFanCircle ρ θ) := by unfold radialFanCircle; fun_prop
    exact (hfc.comp hcir.continuousOn (fun t _ => hcircleD t)).sub continuousOn_const
  have hper : γ 1 = γ 0 := by simp [γ, radialFanCircle, Complex.exp_add]
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0 := by
    intro t _ he
    exact hcircleNe t (hfi (hcircleD t) h0D (sub_eq_zero.mp he))
  have he0 : γ 0 = f ((ρ : ℂ) * Complex.exp (θ * Complex.I)) - f 0 := by
    simp only [γ, radialFanCircle, Complex.ofReal_zero, mul_zero, add_zero]
  have hec : γ c = f ((ρ : ℂ) * Complex.exp (((θ + 2 * Real.pi * c : ℝ) : ℂ) * Complex.I)) - f 0 := by
    have he : (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I * c =
        (((θ + 2 * Real.pi * c : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    dsimp only [γ, radialFanCircle]
    rw [he]
  obtain ⟨L, hL, hLe⟩ := exists_continuousOn_log_lift (γ := γ) (w := 0) hγ hne
  have hLp : L 1 - L 0 = 2 * Real.pi * Complex.I := by
    apply hw ρ hρ hρF θ L hL
    intro t ht
    simpa only [zero_add, γ, radialFanCircle, sub_zero] using hLe t ht
  apply loop_first_arc_positive_of_positive_log_change γ hγ hper hne hc0 hc1
    (by rw [he0]; exact (hdown ρ hρ hρR).1)
    (by rw [hec]; exact (hup ρ hρ hρR).1)
    (by rw [he0]; exact (hdown ρ hρ hρR).2)
    (by rw [hec]; exact (hup ρ hρ hρR).2) _ L hL _ hLp
  · intro t ht he
    exact radialFanCircle_two_ray_times hρ hc0 hc1 ht
      (haxis _ (hcircleR t) he)
  · intro t ht
    simpa only [sub_zero] using hLe t ht

/-- The middle of any three ordered source rays is on the right after
an actual positive local embedding sends the first ray down and the last
ray up along the imaginary axis. -/
theorem positiveLocalWinding_radial_fan_angles
    {f : ℂ → ℂ} {D : Set ℂ}
    (hf : HasPositiveLocalWindingAt f 0) (hD : IsOpen D) (h0D : (0 : ℂ) ∈ D)
    (hfc : ContinuousOn f D) (hfi : InjOn f D)
    (θ₀ θ₁ θ₂ : ℝ) (h01 : θ₀ < θ₁) (h12 : θ₁ < θ₂) (h2 : θ₂ < θ₀ + 2 * Real.pi)
    (R : ℝ) (hR : 0 < R)
    (haxis : ∀ z ∈ ball (0 : ℂ) R, (f z - f 0).re = 0 →
      (∃ r : ℝ, 0 ≤ r ∧ z = (r : ℂ) * Complex.exp (θ₀ * Complex.I)) ∨
      (∃ r : ℝ, 0 ≤ r ∧ z = (r : ℂ) * Complex.exp (θ₂ * Complex.I)))
    (hdown : ∀ ρ : ℝ, 0 < ρ → ρ < R →
      (f ((ρ : ℂ) * Complex.exp (θ₀ * Complex.I)) - f 0).re = 0 ∧
        (f ((ρ : ℂ) * Complex.exp (θ₀ * Complex.I)) - f 0).im < 0)
    (hup : ∀ ρ : ℝ, 0 < ρ → ρ < R →
      (f ((ρ : ℂ) * Complex.exp (θ₂ * Complex.I)) - f 0).re = 0 ∧
        0 < (f ((ρ : ℂ) * Complex.exp (θ₂ * Complex.I)) - f 0).im) :
    ∃ r > 0, ∀ ρ : ℝ, 0 < ρ → ρ < r →
      0 < (f ((ρ : ℂ) * Complex.exp (θ₁ * Complex.I)) - f 0).re := by
  let c := (θ₂ - θ₀) / (2 * Real.pi)
  let u := (θ₁ - θ₀) / (2 * Real.pi)
  have hp : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have hc0 : 0 < c := div_pos (sub_pos.mpr (h01.trans h12)) hp
  have hc1 : c < 1 := (div_lt_one hp).mpr (by linarith)
  have hu0 : 0 < u := div_pos (sub_pos.mpr h01) hp
  have huc : u < c := div_lt_div_of_pos_right (sub_lt_sub_right h12 θ₀) hp
  have hec : θ₀ + 2 * Real.pi * c = θ₂ := by
    dsimp only [c]
    field_simp
    ring
  obtain ⟨r, hr, hpos⟩ := positiveLocalWinding_radial_fan hf hD h0D hfc hfi
    θ₀ c hc0 hc1 R hR (by simpa only [hec] using haxis) hdown
    (by simpa only [hec] using hup)
  refine ⟨r, hr, ?_⟩
  intro ρ hρ hρr
  have hh := hpos ρ hρ hρr u ⟨hu0, huc⟩
  have heu : (θ₀ : ℂ) * Complex.I + 2 * Real.pi * Complex.I * u =
      (θ₁ : ℂ) * Complex.I := by
    dsimp only [u]
    push_cast
    field_simp
    ring
  simpa only [radialFanCircle, heu] using hh

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
