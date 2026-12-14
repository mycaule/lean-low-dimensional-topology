/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticGermIntegralBound
public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticGermBoundedExtension
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! Integral closedness of the original ring of complex analytic function germs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm

/-- An integral fraction is represented by an actual analytic extension of
its locally bounded quotient, on the unchanged neighborhood germ carrier. -/
instance analyticGerms_isIntegrallyClosed {n : ℕ} (z : Fin n → ℂ) :
    IsIntegrallyClosed (analyticGerms z) := by
  let A := analyticGerms z
  let K := FractionRing A
  apply (isIntegrallyClosed_iff K).mpr
  intro x hx
  obtain ⟨F, G, hG, hFG⟩ := IsFractionRing.div_surjective A x
  have hGne : G ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hG
  obtain ⟨f, hf, hFrep⟩ := Subring.mem_map.mp F.property
  obtain ⟨g, hg, hGrep⟩ := Subring.mem_map.mp G.property
  change AnalyticAt ℂ f z at hf
  change AnalyticAt ℂ g z at hg
  have hgne : ¬ ∀ᶠ y in 𝓝 z, g y = 0 := by
    intro hzero
    apply hGne
    apply Subtype.ext
    rw [← hGrep]
    exact (Germ.coe_eq.mpr hzero).trans Germ.coe_zero
  have hint : IsIntegral A (algebraMap A K F / algebraMap A K G) := hFG ▸ hx
  obtain ⟨C, hC⟩ := integral_fraction_eventually_bounded z F G hGne hint f g hf hg hFrep hGrep
  obtain ⟨q, hq, hqeq⟩ := exists_analytic_quotient_of_eventually_bounded hf hg hgne hC
  let Q : A := ⟨Germ.coeRingHom (𝓝 z) q, Subring.mem_map.mpr ⟨q, hq, rfl⟩⟩
  have hprod : G * (G * Q - F) = 0 := by
    apply Subtype.ext
    change G.val * (G.val * Q.val - F.val) = 0
    rw [← hGrep, ← hFrep]
    change Germ.coeRingHom (𝓝 z) g *
      (Germ.coeRingHom (𝓝 z) g * Germ.coeRingHom (𝓝 z) q - Germ.coeRingHom (𝓝 z) f) = 0
    rw [← map_mul, ← map_sub, ← map_mul, ← Germ.coe_zero]
    apply Germ.coe_eq.mpr
    filter_upwards [hqeq] with y hy
    change g y * (g y * q y - f y) = 0
    by_cases hgy : g y = 0
    · rw [hgy, zero_mul]
    · rw [hy hgy, mul_div_cancel₀ _ hgy, sub_self, mul_zero]
  have hfactor : G * Q = F := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hGne)
  refine ⟨Q, ?_⟩
  rw [← hFG]
  apply (eq_div_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hG)).mpr
  rw [← map_mul, mul_comm Q G, hfactor]

end LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
