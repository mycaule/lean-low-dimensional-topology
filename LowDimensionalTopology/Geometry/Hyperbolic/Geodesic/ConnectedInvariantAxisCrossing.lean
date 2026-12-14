/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.HyperbolicReflectionPencils
public import Mathlib.Analysis.SpecificLimits.Normed

/-! A nonempty connected set invariant under a hyperbolic isometry meets
every geodesic crossing its axis. In dilation coordinates a crossing line
is a semicircle containing zero in its Euclidean interior. One orbit has
points inside and outside that circle, so the intermediate value theorem
supplies the required intersection. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Mobius
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

private theorem dilation_mul_inverse (k : ℝ) (hk : 0 < k) (z : ℍ) :
    verticalDilationSL k hk • (verticalDilationSL k⁻¹ (inv_pos.mpr hk) • z) = z := by
  apply UpperHalfPlane.ext
  rw [verticalDilationSL_coe, verticalDilationSL_coe, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ hk.ne', Complex.ofReal_one, one_mul]

private theorem dilation_inverse_mem_iff (K : Set ℍ) (k : ℝ) (hk : 0 < k)
    (hK : ∀ z, verticalDilationSL k hk • z ∈ K ↔ z ∈ K) (z : ℍ) :
    verticalDilationSL k⁻¹ (inv_pos.mpr hk) • z ∈ K ↔ z ∈ K := by
  have hh := hK (verticalDilationSL k⁻¹ (inv_pos.mpr hk) • z)
  rw [dilation_mul_inverse] at hh
  exact hh.symm

private theorem dilation_powers_mem (K : Set ℍ) (k : ℝ) (hk : 0 < k)
    (hK : ∀ z, z ∈ K → verticalDilationSL k hk • z ∈ K)
    (w : ℍ) (hw : w ∈ K) (n : ℕ) :
    verticalDilationSL (k ^ n) (pow_pos hk n) • w ∈ K := by
  induction n with
  | zero =>
    have he : verticalDilationSL (k ^ 0) (pow_pos hk 0) • w = w := by
      apply UpperHalfPlane.ext
      rw [verticalDilationSL_coe]
      simp only [pow_zero, Complex.ofReal_one, one_mul]
    exact he.symm ▸ hw
  | succ n ih =>
    have he : verticalDilationSL (k ^ (n + 1)) (pow_pos hk (n + 1)) • w =
        verticalDilationSL k hk • (verticalDilationSL (k ^ n) (pow_pos hk n) • w) := by
      apply UpperHalfPlane.ext
      rw [verticalDilationSL_coe, verticalDilationSL_coe, verticalDilationSL_coe, pow_succ]
      push_cast
      ring
    exact he.symm ▸ hK _ ih

private theorem connected_dilation_invariant_inter_circle
    (K : Set ℍ) (hK : IsConnected K) (k : ℝ) (hk : 1 < k)
    (hKinv : ∀ z, verticalDilationSL k (lt_trans zero_lt_one hk) • z ∈ K ↔ z ∈ K)
    (c r : ℝ) (hr : 0 < r) (hcr : |c| < r) :
    (K ∩ (HalfPlaneLine.circle c r hr).carrier).Nonempty := by
  let hk0 := lt_trans zero_lt_one hk
  obtain ⟨w, hw⟩ := hK.1
  have hki : 0 < k⁻¹ := inv_pos.mpr hk0
  have hki1 : k⁻¹ < 1 := (inv_lt_one₀ hk0).mpr hk
  have hinv := dilation_inverse_mem_iff K k hk0 hKinv
  have hsmall : Tendsto (fun n : ℕ =>
      ‖(((k⁻¹) ^ n : ℝ) : ℂ) * (w : ℂ) - (c : ℂ)‖) atTop (𝓝 |c|) := by
    have hh := ((tendsto_pow_atTop_nhds_zero_of_lt_one hki.le hki1).ofReal.mul_const
      (w : ℂ)).sub_const (c : ℂ)
    simpa only [Complex.ofReal_zero, zero_mul, zero_sub, norm_neg, Complex.norm_real,
      Real.norm_eq_abs] using hh.norm
  obtain ⟨n, hn⟩ := (hsmall.eventually (Iio_mem_nhds hcr)).exists
  let a := verticalDilationSL ((k⁻¹) ^ n) (pow_pos hki n) • w
  have ha : a ∈ K := dilation_powers_mem K k⁻¹ hki (fun z hz => (hinv z).mpr hz) w hw n
  have har : ‖(a : ℂ) - (c : ℂ)‖ < r := by
    simpa only [a, verticalDilationSL_coe] using hn
  have hlarge : Tendsto (fun n : ℕ => k ^ n * w.im) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hk).atTop_mul_const w.im_pos
  obtain ⟨m, hm⟩ := (hlarge.eventually (eventually_gt_atTop r)).exists
  let b := verticalDilationSL (k ^ m) (pow_pos hk0 m) • w
  have hb : b ∈ K := dilation_powers_mem K k hk0 (fun z hz => (hKinv z).mpr hz) w hw m
  have hbr : r < ‖(b : ℂ) - (c : ℂ)‖ := by
    have hi := Complex.abs_im_le_norm ((b : ℂ) - (c : ℂ))
    have hbim : (((b : ℂ) - (c : ℂ))).im = k ^ m * w.im := by
      rw [show (b : ℂ) = ((k ^ m : ℝ) : ℂ) * (w : ℂ) from verticalDilationSL_coe _ _ w]
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, sub_zero, UpperHalfPlane.coe_im]
    rw [hbim, abs_of_pos (lt_trans hr hm)] at hi
    exact lt_of_lt_of_le hm hi
  obtain ⟨z, hz, hzr⟩ := hK.2.intermediate_value ha hb
    (show ContinuousOn (fun z : ℍ => ‖(z : ℂ) - (c : ℂ)‖) K by fun_prop) ⟨har.le, hbr.le⟩
  exact ⟨z, hz, hzr⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every nonempty connected invariant set crosses every genuine geodesic
transverse to the axis of the same hyperbolic isometry. No properness,
discreteness or local-finiteness assumption on a surrounding group is needed. -/
theorem connected_invariant_inter_of_hyperbolic_axis_crossing
    (D : Deck) (hD : realSLMobius D ≠ 1) (htD : 4 < (Matrix.trace D.val) ^ 2)
    (L : HalfPlaneLine) (hne : L ≠ hHyperbolicAxis D hD htD)
    (hcross : (L.carrier ∩ (hHyperbolicAxis D hD htD).carrier).Nonempty)
    (K : Set ℍ) (hK : IsConnected K) (hKinv : ∀ z, D • z ∈ K ↔ z ∈ K) :
    (K ∩ L.carrier).Nonempty := by
  obtain ⟨Q, k, hk, hk1, haxis, _hT, hact⟩ := hHyperbolicAxis_normalizer D hD htD
  let q := Matrix.SpecialLinearGroup.mapGL ℝ Q
  let N := L.realGLMap q
  let K' := (Q • · : ℍ → ℍ) '' K
  have hK' : IsConnected K' := hK.image (Q • ·) (Homeomorph.smul Q).continuous.continuousOn
  have hNne : N ≠ HalfPlaneLine.vertical 0 := by
    intro he
    have hA := hHyperbolicAxis_realSL_image D Q hD htD haxis
    have hh : L.realGLMap q = (hHyperbolicAxis D hD htD).realGLMap q := he.trans hA.symm
    have hi := congrArg (fun T : HalfPlaneLine => T.realGLMap q⁻¹) hh
    exact hne (by simpa only [HalfPlaneLine.realGLMap_inv] using hi)
  have hNcross : (N.carrier ∩ (HalfPlaneLine.vertical 0).carrier).Nonempty := by
    obtain ⟨z, hzL, hzA⟩ := hcross
    refine ⟨Q • z, ?_, ?_⟩
    · rw [show N.carrier = (Q • · : ℍ → ℍ) '' L.carrier from L.realGLMap_carrier q]
      exact ⟨z, hzL, rfl⟩
    · rw [haxis] at hzA
      exact hzA
  have hKnorm (z : ℍ) : verticalDilationSL k hk • z ∈ K' ↔ z ∈ K' := by
    constructor
    · rintro ⟨w, hw, he⟩
      have hv : D⁻¹ • w ∈ K := (hKinv (D⁻¹ • w)).mp (by simpa only [smul_inv_smul] using hw)
      refine ⟨D⁻¹ • w, hv, ?_⟩
      apply MulAction.injective (verticalDilationSL k hk)
      calc
        verticalDilationSL k hk • (Q • (D⁻¹ • w)) = Q • w := by
          rw [← hact]
          simp only [mul_smul, inv_smul_smul, smul_inv_smul]
        _ = verticalDilationSL k hk • z := he
    · rintro ⟨w, hw, rfl⟩
      refine ⟨D • w, (hKinv w).mpr hw, ?_⟩
      simpa only [mul_smul, inv_smul_smul] using hact (Q • w)
  have hhit : (K' ∩ N.carrier).Nonempty := by
    cases hN : N with
    | vertical x =>
      obtain ⟨z, hz, hz0⟩ := hNcross
      rw [hN] at hz
      have hx : x = 0 := hz.symm.trans hz0
      exact (hNne (hN.trans (congrArg HalfPlaneLine.vertical hx))).elim
    | circle c r hr =>
      obtain ⟨z, hz, hz0⟩ := hNcross
      rw [hN] at hz
      have hzsq := norm_sub_real_eq_radius_sq hz
      change z.re = 0 at hz0
      rw [hz0] at hzsq
      have hcr : |c| < r := by
        rw [abs_lt]
        constructor <;> nlinarith [z.im_pos, sq_nonneg (c - r), sq_nonneg (c + r)]
      rcases lt_or_gt_of_ne hk1 with hklt | hkgt
      · exact connected_dilation_invariant_inter_circle K' hK' k⁻¹ ((one_lt_inv₀ hk).mpr hklt)
          (dilation_inverse_mem_iff K' k hk hKnorm) c r hr hcr
      · exact connected_dilation_invariant_inter_circle K' hK' k hkgt hKnorm c r hr hcr
  obtain ⟨z, hzK, hzN⟩ := hhit
  obtain ⟨w, hw, rfl⟩ := hzK
  refine ⟨w, hw, ?_⟩
  rw [show N.carrier = (Q • · : ℍ → ℍ) '' L.carrier from L.realGLMap_carrier q] at hzN
  obtain ⟨v, hv, he⟩ := hzN
  exact MulAction.injective Q he ▸ hv

end LowDimensionalTopology.Geometry.Hyperbolic
