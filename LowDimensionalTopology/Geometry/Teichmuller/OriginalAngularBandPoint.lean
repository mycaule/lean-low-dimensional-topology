/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularPantsBoundaryStrip
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCompactSupport

/-! Polar parameters of the actual closed angular band. The first parameter
is in radians modulo a full deck period and the second is normalized height. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)

def bandArg (θ : Width) (u : I) : ℝ :=
  Real.pi / 2 - (θ : ℝ) + 2 * θ * (u : ℝ)

theorem bandArg_mem (θ : Width) (u : I) : bandArg θ u ∈ interval θ := by
  change Real.pi / 2 - (θ : ℝ) ≤ _ ∧ _ ≤ Real.pi / 2 + (θ : ℝ)
  unfold bandArg
  constructor <;> nlinarith [θ.property.1, u.property.1, u.property.2]

theorem bandArg_bounds (θ : Width) (u : I) :
    0 < bandArg θ u ∧ bandArg θ u < Real.pi := by
  obtain ⟨h, k⟩ := bandArg_mem θ u
  change Real.pi / 2 - (θ : ℝ) ≤ bandArg θ u at h
  change bandArg θ u ≤ Real.pi / 2 + (θ : ℝ) at k
  constructor <;> linarith [θ.property.2]

theorem bandArg_injective (θ : Width) : Function.Injective (bandArg θ) := by
  intro a b h
  have hθ : 0 < 2 * (θ : ℝ) := mul_pos (by norm_num) θ.property.1
  exact Subtype.ext (mul_left_cancel₀ hθ.ne' (add_left_cancel h))

/-- The actual half-plane point with the prescribed positive radius and argument. -/
def bandPoint (θ : Width) (s r : ℝ) (u : I) : ℍ :=
  ⟨(Real.exp (s / Real.pi * r) : ℂ) * Circle.exp (bandArg θ u), by
    have h := Real.sin_pos_of_pos_of_lt_pi (bandArg_bounds θ u).1 (bandArg_bounds θ u).2
    change 0 < ((Real.exp _ : ℂ) * Complex.exp (↑(bandArg θ u) * Complex.I)).im
    rw [Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.I_im, zero_add, zero_mul, mul_one, add_zero] using
      mul_pos (Real.exp_pos (s / Real.pi * r)) h⟩

theorem bandPoint_arg (θ : Width) (s r : ℝ) (u : I) :
    Complex.arg (bandPoint θ s r u : ℂ) = bandArg θ u := by
  change Complex.arg ((Real.exp _ : ℂ) * (Circle.exp (bandArg θ u) : ℂ)) = _
  rw [Complex.arg_real_mul _ (Real.exp_pos _)]
  exact Circle.arg_exp (by linarith [(bandArg_bounds θ u).1, Real.pi_pos]) (bandArg_bounds θ u).2.le

theorem bandPoint_norm (θ : Width) (s r : ℝ) (u : I) :
    ‖(bandPoint θ s r u : ℂ)‖ = Real.exp (s / Real.pi * r) := by
  change ‖(Real.exp _ : ℂ) * (Circle.exp (bandArg θ u) : ℂ)‖ = _
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem continuous_bandPoint (θ : Width) (s : ℝ) :
    Continuous (fun p : ℝ × I => bandPoint θ s p.1 p.2) := by
  unfold bandPoint bandArg
  fun_prop

theorem bandPoint_mem (θ : Width) (s r : ℝ) (u : I) :
    bandPoint θ s r u ∈ closedAngularBand θ := by
  change Complex.arg (bandPoint θ s r u : ℂ) ∈ interval θ
  rw [bandPoint_arg]
  exact bandArg_mem θ u

theorem bandPoint_turn (θ : Width) (s r : ℝ) (u : I) (n : ℤ) :
    bandPoint θ s (r + n * (2 * Real.pi)) u =
      hLogDilationSL (n * s) • bandPoint θ s r u := by
  apply UpperHalfPlane.ext
  rw [hLogDilationSL_coe]
  change (Real.exp _ : ℂ) * _ = _ * ((Real.exp _ : ℂ) * _)
  rw [show s / Real.pi * (r + n * (2 * Real.pi)) =
        2 * (n * s) + s / Real.pi * r by field_simp; ring,
    Real.exp_add, Complex.ofReal_mul, mul_assoc]

theorem bandPoint_injective (θ : Width) {s : ℝ} (hs : 0 < s)
    {r t : ℝ} {u v : I} (h : bandPoint θ s r u = bandPoint θ s t v) :
    r = t ∧ u = v := by
  have ha := congrArg (fun z : ℍ => Complex.arg (z : ℂ)) h
  have hn := congrArg (fun z : ℍ => ‖(z : ℂ)‖) h
  simp only [bandPoint_arg] at ha
  simp only [bandPoint_norm] at hn
  exact ⟨mul_left_cancel₀ (div_pos hs Real.pi_pos).ne' (Real.exp_injective hn), bandArg_injective θ ha⟩

theorem exists_bandPoint (θ : Width) {s : ℝ} (hs : 0 < s)
    (z : ℍ) (hz : z ∈ closedAngularBand θ) :
    ∃ (r : ℝ) (u : I), bandPoint θ s r u = z := by
  rw [mem_closedAngularBand_iff, abs_le] at hz
  have hθ : 0 < 2 * (θ : ℝ) := mul_pos (by norm_num) θ.property.1
  let u : I := ⟨(Complex.arg (z : ℂ) - Real.pi / 2 + θ) / (2 * θ),
    (div_nonneg (by linarith [hz.1]) hθ.le), (div_le_one hθ).mpr (by linarith [hz.2])⟩
  have hu : bandArg θ u = Complex.arg (z : ℂ) := by
    dsimp only [bandArg, u]
    rw [mul_div_cancel₀ _ hθ.ne']
    ring
  refine ⟨Real.log ‖(z : ℂ)‖ / (s / Real.pi), u, ?_⟩
  apply UpperHalfPlane.ext
  change (Real.exp _ : ℂ) * Complex.exp (↑(bandArg θ u) * Complex.I) = (z : ℂ)
  rw [hu, mul_div_cancel₀ _ (div_pos hs Real.pi_pos).ne',
    Real.exp_log (norm_pos_iff.mpr z.ne_zero)]
  exact Complex.norm_mul_exp_arg_mul_I _

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
