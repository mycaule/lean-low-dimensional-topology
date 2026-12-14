/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamilyCircleIntegral

/-! Analytic dependence of a Cauchy quotient integral with a nonvanishing denominator on the circle. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamily


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "S" => sphere (0 : ℂ)


theorem isUnit_of_nonvanishing {K : Type*} [TopologicalSpace K] {f : C(K, ℂ)}
    (hf : ∀ w, f w ≠ 0) : IsUnit f := by
  refine IsUnit.of_mul_eq_one (⟨fun w => (f w)⁻¹, f.continuous.inv₀ hf⟩ : C(K, ℂ)) ?_
  ext w
  exact mul_inv_cancel₀ (hf w)

theorem inverse_apply {K : Type*} [TopologicalSpace K] (f : C(K, ℂ)) (hu : IsUnit f) (w : K) :
    Ring.inverse f w = (f w)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  exact congrArg (fun u : C(K, ℂ) => u w) (Ring.inverse_mul_cancel f hu)

theorem nonzero_on_circle {R : ℝ} (hr : 0 < R) (w : S R) : w.val ≠ 0 := by
  have hw := mem_sphere.mp w.property
  rintro h
  rw [h, dist_self] at hw
  exact hr.ne hw

def reciprocalOnCircle {R : ℝ} (hr : 0 < R) : C(S R, ℂ) :=
  ⟨fun w => w.val⁻¹, continuous_subtype_val.inv₀ (nonzero_on_circle hr)⟩

theorem analytic_circle_ratio {f g : E × ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ R : ℝ, 0 < R → R < r →
      (∀ w ∈ S R, g (0, w) ≠ 0) →
        AnalyticAt ℂ (fun y : E => ∮ w in C(0, R), w⁻¹ • (f (y,w) / g (y,w))) 0 := by
  obtain ⟨r, hr, hf'⟩ := analytic_circle_family hf
  obtain ⟨s, hs, hg'⟩ := analytic_circle_family hg
  refine ⟨min r s, lt_min hr hs, ?_⟩
  intro R hR hsmall hn
  obtain ⟨F, hF, heF⟩ := hf' R hR (lt_min_iff.mp hsmall).1
  obtain ⟨G, hG, heG⟩ := hg' R hR (lt_min_iff.mp hsmall).2
  have hu : IsUnit (G 0) := isUnit_of_nonvanishing fun w => by
    rw [heG.self_of_nhds w]
    exact hn _ w.property
  have hi : AnalyticAt ℂ (Ring.inverse ∘ G) 0 := (analyticAt_inverse (𝕜 := ℂ) hu.unit).comp (f := G) hG
  have hh : AnalyticAt ℂ (fun y => reciprocalOnCircle hR * (F y * Ring.inverse (G y))) 0 :=
    analyticAt_const.mul (hF.mul hi)
  apply (((boundaryIntegral hR.le).analyticAt _).comp hh).congr
  filter_upwards [heF, heG, hG.continuousAt.preimage_mem_nhds
    (Units.isOpen.mem_nhds hu)] with y hy hy' hgy
  apply boundaryIntegral_eq
  intro w
  simp only [ContinuousMap.mul_apply, inverse_apply (G y) hgy, hy, hy', div_eq_mul_inv,
    smul_eq_mul]
  rfl

end LowDimensionalTopology.Geometry.Teichmuller.AnalyticFamily
