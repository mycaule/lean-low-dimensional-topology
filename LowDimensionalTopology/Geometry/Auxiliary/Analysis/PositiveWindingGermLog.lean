/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.SensePreservingLocalWinding
public import Mathlib.Analysis.Complex.CoveringMap

/-! A continuous logarithm of a punctured germ divided by its argument.
A single positive winding makes the logarithm periodic on the covering plane. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis

open Metric Filter
open scoped Real
private theorem periodic_log_descend (L : C(ℂ, ℂ))
    (h : Function.Periodic L (2 * π * Complex.I)) :
    ∃ u : ℂ → ℂ, ContinuousOn u {z | z ≠ 0} ∧ ∀ z, u (Complex.exp z) = L z := by
  let u := fun z => L (Complex.log z)
  have hu (z : ℂ) : u (Complex.exp z) = L z := by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (Complex.exp_log (Complex.exp_ne_zero z))
    unfold u
    rw [hk, ← zsmul_eq_mul, h.zsmul]
  refine ⟨u, continuousOn_iff_continuous_domRestrict.mpr ?_, hu⟩
  apply Complex.isAddQuotientCoveringMap_exp.toIsQuotientMap.continuous_iff.mpr
  change Continuous (u ∘ Complex.exp)
  rw [show u ∘ Complex.exp = L from funext hu]
  exact L.continuous

private theorem periodic_log_of_one_turn (f : ℂ → ℂ) (p : ℂ) {r : ℝ} (hr : 0 < r)
    (L : C(ℂ, ℂ))
    (hL : ∀ w, ‖Complex.exp w‖ ≤ r →
      Complex.exp (L w + w) = f (p + Complex.exp w) - f p)
    (hper : ∀ w, Complex.exp (L (w + 2 * π * Complex.I)) = Complex.exp (L w))
    (hturn : ∀ F : ℝ → ℂ, ContinuousOn F (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1,
        Complex.exp (F t) = f (p + r * Complex.exp (2 * π * Complex.I * t)) - f p) →
      F 1 - F 0 = 2 * π * Complex.I) :
    Function.Periodic L (2 * π * Complex.I) := by
  let w := (Real.log r : ℂ)
  let P := 2 * π * Complex.I
  let a := fun t : ℝ => w + P * t
  have ha : Continuous a := by unfold a; fun_prop
  have hw : Complex.exp w = r := by simp [w, ← Complex.ofReal_exp, Real.exp_log hr]
  have hnorm (t : ℝ) : ‖Complex.exp (a t)‖ ≤ r := by
    rw [Complex.norm_exp]
    simp [a, w, P, Real.exp_log hr]
  have h := hturn (fun t => L (a t) + a t) ((L.continuous.comp ha).add ha).continuousOn
    (fun t _ => by rw [hL _ (hnorm t), show Complex.exp (a t) = r * Complex.exp (P * t)
      from by rw [show a t = w + P * t from rfl, Complex.exp_add, hw]])
  change (L (a 1) + a 1) - (L (a 0) + a 0) = P at h
  simp only [a, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, add_zero] at h
  have h0 : L (w + P) = L w := by linear_combination h
  have he : (fun z => L (z + P)) = L :=
    Complex.isCoveringMap_exp.eq_of_comp_eq
      (L.continuous.comp (continuous_id.add continuous_const)) L.continuous
      (funext fun z => Subtype.ext (hper z)) w h0
  exact fun z => congrFun he z

/-- Positive local winding gives a genuine continuous logarithm of the
displacement ratio on a whole sufficiently small punctured disk. -/
theorem HasPositiveLocalWindingAt.exists_germ_log
    {f : ℂ → ℂ} {p : ℂ} (hw : HasPositiveLocalWindingAt f p)
    {U : Set ℂ} (hU : IsOpen U) (hp : p ∈ U)
    (hc : ContinuousOn f U) (hi : InjOn f U) :
    ∃ r > 0, ball p r ⊆ U ∧ ∃ u : ℂ → ℂ, ContinuousOn u {z | z ≠ 0} ∧
      ∀ z, z ≠ 0 → ‖z‖ ≤ r → Complex.exp (u z) * z = f (p + z) - f p := by
  obtain ⟨δ, hδ, hwind⟩ := hw
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU p hp
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hδ hε)
  have hrε := hr'.trans_le (min_le_right _ _)
  have hmem (z : ℂ) (hz : ‖z‖ ≤ r) : p + z ∈ U :=
    hsub (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hz.trans_lt hrε)
  let k := fun z : ℂ => (r / max r ‖z‖) • z
  have hk : Continuous k := by
    have hd : Continuous (fun z : ℂ => r / max r ‖z‖) :=
      continuous_const.div (continuous_const.max continuous_norm)
        (fun z => (hr.trans_le (le_max_left _ _)).ne')
    exact hd.smul continuous_id
  have hk₁ (z : ℂ) (h : ‖z‖ ≤ r) : k z = z := by
    unfold k
    rw [max_eq_left h, div_self hr.ne', one_smul]
  have hk₂ (z : ℂ) : ‖k z‖ ≤ r := by
    rcases le_total ‖z‖ r with h | h
    · rwa [hk₁ z h]
    · have hpos := hr.trans_le h
      rw [show k z = (r / ‖z‖) • z by simp only [k, max_eq_right h],
        norm_smul, Real.norm_of_nonneg (div_pos hr hpos).le, div_mul_cancel₀ _ hpos.ne']
  let G := fun z : ℂ => (f (p + k z) - f p) / z
  have hG (w : ℂ) : G (Complex.exp w) ≠ 0 := by
    refine div_ne_zero (sub_ne_zero.mpr fun h => ?_) (Complex.exp_ne_zero w)
    have he := hi (hmem _ (hk₂ _)) hp h
    exact (smul_ne_zero (div_pos hr (hr.trans_le (le_max_left r ‖Complex.exp w‖))).ne'
      (Complex.exp_ne_zero w)) (add_eq_left.mp he)
  let q : C(ℂ, {z : ℂ // z ≠ 0}) :=
    ⟨fun w => ⟨G (Complex.exp w), hG w⟩, Continuous.subtype_mk
      (((hc.comp_continuous (continuous_const.add (hk.comp Complex.continuous_exp))
        (fun _ => hmem _ (hk₂ _))).sub continuous_const).div Complex.continuous_exp
          Complex.exp_ne_zero) _⟩
  obtain ⟨L, ⟨_, hL⟩, _⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    q 0 (Complex.log (G (Complex.exp 0))) (Subtype.ext (Complex.exp_log (hG _)))
  have hexp (w : ℂ) : Complex.exp (L w) = G (Complex.exp w) :=
    congrArg Subtype.val (congrFun hL w)
  have hval (w : ℂ) (h : ‖Complex.exp w‖ ≤ r) :
      Complex.exp (L w + w) = f (p + Complex.exp w) - f p := by
    rw [Complex.exp_add, hexp]
    unfold G
    rw [hk₁ _ h, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
  have hper := periodic_log_of_one_turn f p hr L hval
    (fun w => by rw [hexp, hexp, Complex.exp_periodic])
    (hwind r hr (hr'.trans_le (min_le_left _ _)))
  obtain ⟨u, hu, huL⟩ := periodic_log_descend L hper
  refine ⟨r, hr, (ball_subset_ball hrε.le).trans hsub, u, hu, ?_⟩
  intro z hz h
  have hh := hval (Complex.log z) (by rwa [Complex.exp_log hz])
  rw [Complex.exp_add, ← huL, Complex.exp_log hz] at hh
  exact hh


end LowDimensionalTopology.Geometry.Auxiliary.Analysis
