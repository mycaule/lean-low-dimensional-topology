/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticStraightPatch

/-! The normalized Euclidean length clock straightens a quadratic segment
in one direction for its entire open interval. Neither endpoint needs to be regular. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.QuadraticArc
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal

open Metric Auxiliary.RegularArc

variable {f : ℝ → ℂ} {ψ : ℂ → ℂ}

/-- Local straight charts imply rectifiability on the entire closed arc. -/
theorem bounded_variation (hc : Continuous f) (hi : InjOn f (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ e, StraightAt f e t) :
    BoundedVariationOn f (Icc 0 1) := by
  apply boundedVariationOn_Icc_of_nhdsWithin
  intro t ht
  obtain ⟨e, he⟩ := h t ht
  obtain ⟨a, b, _, _, r, g, _, _, htab, hmem, _, hr, hm, hf, _, hg⟩ :=
    patch_of_straight ht hc hi he
  exact ⟨_, hmem, boundedVariation (htab.1.trans htab.2) hf hr hm (fun _ hs => (hg _ hs).1)⟩

/-- Local natural coordinates with straight image on the open arc. -/
def NaturalInterior (f : ℝ → ℂ) (ψ : ℂ → ℂ) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1, ∃ e : ℂ → ℂ, StraightAt f e t ∧
    ∀ᶠ u in 𝓝 t, AnalyticAt ℂ e (f u) ∧ deriv e (f u) ^ 2 = ψ (f u)

private theorem direction_scale {v : ℂ} {r : ℝ} (hr : 0 < r) :
    (v * (r : ℂ)) ^ 2 / (‖(v * (r : ℂ)) ^ 2‖ : ℂ) =
      v ^ 2 / (‖v ^ 2‖ : ℂ) := by
  rw [mul_pow, norm_mul, norm_pow (r : ℂ), Complex.norm_real, Real.norm_of_nonneg hr.le,
    Complex.ofReal_mul, Complex.ofReal_pow]
  exact mul_div_mul_right _ _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.ne'))

variable {l : ℝ} (hl : 0 < l) (hc : Continuous f) (hi : InjOn f (Icc 0 1))
    (hBV : BoundedVariationOn f (Icc 0 1))
    (hlen : ∀ u ∈ Icc (0 : ℝ) 1, variationOnFromTo f (Icc 0 1) 0 u = l * u)
    (hnat : NaturalInterior f ψ)

include hl hc hi hBV hlen hnat in
theorem velocity_direction {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ v : ℂ, v ≠ 0 ∧ ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ f u ∧
      ∃ s : ℝ, 0 < s ∧ ψ (f u) * deriv f u ^ 2 = (v * (s : ℂ)) ^ 2 := by
  obtain ⟨e, he, he'⟩ := hnat t ht
  obtain ⟨a, b, A, v, r, g, ha, hb, _, hmem, hv, hr, hm, hf, heq, hg⟩ :=
    patch_of_straight (Ioo_subset_Icc_self ht) hc hi he
  rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht.1 ht.2), _root_.mem_nhds_iff] at hmem
  obtain ⟨U, hU, hUo, htU⟩ := hmem
  refine ⟨v, hv, ?_⟩
  filter_upwards [hUo.mem_nhds htU, he'] with u hu hξ
  have hu' : u ∈ Ioo a b := by
    rw [← interior_Icc]
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (hUo.mem_nhds hu) hU)
  obtain ⟨s, hs, hds⟩ := derivative_coordinate hBV hl hlen ha hb hf hr hm hg hu'
  have hru : r u ∈ Icc (r a) (r b) := by
    rw [← ContinuousOn.image_Icc_of_monotoneOn (hu'.1.trans hu'.2).le hr hm]
    exact mem_image_of_mem _ (hU hu)
  have hdf : DifferentiableAt ℝ f u :=
    (((hg _ hru).1.differentiableAt one_ne_zero).comp u hds.differentiableAt).congr_of_eventuallyEq
      (hf.eventuallyEq_of_mem (Icc_mem_nhds hu'.1 hu'.2))
  refine ⟨hdf, s, hs, ?_⟩
  have hd₁ := hξ.1.differentiableAt.hasDerivAt.comp u hdf.hasDerivAt
  have hd₂ : HasDerivAt (fun z => A + (r z : ℂ) * v) ((s : ℂ) * v) u := by
    have hds' : HasDerivAt (fun z => (r z : ℂ)) (s : ℂ) u := by
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u hds
    exact (hds'.mul_const v).const_add _
  have heq' : (e ∘ f) =ᶠ[𝓝 u] fun z => A + (r z : ℂ) * v :=
    (eventually_mem_set.mpr (Icc_mem_nhds hu'.1 hu'.2)).mono heq
  rw [← hξ.2, ← mul_pow, hd₁.unique (hd₂.congr_of_eventuallyEq heq'), mul_comm (s : ℂ)]

include hl hc hi hBV hlen hnat in
/-- The entire arc becomes horizontal after just one unit rotation. -/
theorem horizontal_after_unit_rotation :
    ∃ c : ℂ, ‖c‖ = 1 ∧ IsHorizontalArc (fun z => c * ψ z) f 0 1 := by
  let T := Ioo (0 : ℝ) 1
  let W := fun t => ψ (f t) * deriv f t ^ 2
  let P := fun t : T => W t / (‖W t‖ : ℂ)
  have hvel := fun (t : T) => velocity_direction hl hc hi hBV hlen hnat t.property
  have hne (t : T) : W t ≠ 0 := by
    obtain ⟨v, hv, h⟩ := hvel t
    obtain ⟨_, s, hs, he⟩ := h.self_of_nhds
    dsimp only [W]
    rw [he]
    exact pow_ne_zero 2 (mul_ne_zero hv (Complex.ofReal_ne_zero.mpr hs.ne'))
  have hlc : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq P).mpr
    intro t
    obtain ⟨v, _, h⟩ := hvel t
    have heq (u : T) (hu : ∃ s : ℝ, 0 < s ∧ W u = (v * (s : ℂ)) ^ 2) :
        P u = v ^ 2 / (‖v ^ 2‖ : ℂ) := by
      obtain ⟨s, hs, hs'⟩ := hu
      dsimp only [P]
      rw [hs']
      exact direction_scale hs
    filter_upwards [(continuous_subtype_val.tendsto t).eventually h] with u hu
    exact (heq u hu.2).trans (heq t h.self_of_nhds.2).symm
  let : PreconnectedSpace T := Subtype.preconnectedSpace isPreconnected_Ioo
  let t₀ : T := ⟨1/2, by constructor <;> norm_num⟩
  refine ⟨(P t₀)⁻¹, ?_, fun t ht => ?_⟩
  · rw [norm_inv]
    simp only [P, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (hne t₀)), inv_one]
  let u := (⟨t, ht⟩ : T)
  obtain ⟨_, _, hv⟩ := hvel u
  have hd : deriv f t ≠ 0 := fun h => hne u (by
    change ψ (f t) * deriv f t ^ 2 = 0
    rw [h, zero_pow (by decide : 2 ≠ 0), mul_zero])
  have he : (P t₀)⁻¹ * ψ (f t) * deriv f t ^ 2 = (‖W u‖ : ℂ) := by
    rw [hlc.apply_eq_of_preconnectedSpace t₀ u, mul_assoc]
    change (W u / (‖W u‖ : ℂ))⁻¹ * W u = _
    rw [inv_div, div_mul_cancel₀ _ (hne u)]
  have hpos := norm_pos_iff.mpr (hne u)
  refine ⟨hv.self_of_nhds.1, hd, ?_, by rw [he, Complex.ofReal_im], ?_⟩
  · intro hz
    change (P t₀)⁻¹ * ψ (f t) = 0 at hz
    rw [hz, zero_mul] at he
    exact (Complex.ofReal_ne_zero.mpr hpos.ne') he.symm
  · rw [he, Complex.ofReal_re]
    exact hpos

end LowDimensionalTopology.Geometry.Teichmuller.QuadraticArc
