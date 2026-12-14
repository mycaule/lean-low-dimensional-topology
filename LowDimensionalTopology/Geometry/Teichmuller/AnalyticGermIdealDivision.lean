/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticGermSubstitution

/-! Division in affine coordinates gives finite generation of the original germ ideal. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {z : E}

theorem germOf_division {f g q u : E → ℂ} {d : ℕ}
    {v : E → F} {b : ℕ → F → ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (hq : AnalyticAt ℂ q z) (hu : AnalyticAt ℂ u z) (hv : AnalyticAt ℂ v z) (hv0 : v z = 0)
    (hb : ∀ j, AnalyticAt ℂ (b j) 0)
    (he : ∀ᶠ y in 𝓝 z, g y = f y * q y + ∑ j ∈ Finset.range d, b j (v y) * u y ^ j) :
    germOf hg = germOf hf * germOf hq +
      ∑ j ∈ Finset.range d, germSubstitution hv hv0 (germOf (hb j)) * germOf hu ^ j := by
  apply (analyticGerms z).subtype_injective
  simp only [map_add, map_mul, map_sum, map_pow, germSubstitution_germOf]
  change Germ.coeRingHom (𝓝 z) g =
    Germ.coeRingHom (𝓝 z) f * Germ.coeRingHom (𝓝 z) q +
      ∑ j ∈ Finset.range d, Germ.coeRingHom (𝓝 z) (b j ∘ v) * Germ.coeRingHom (𝓝 z) u ^ j
  simp only [← map_pow, ← map_mul, ← map_sum, ← map_add]
  apply Germ.coe_eq.mpr
  filter_upwards [he] with y hy
  simpa only [Pi.add_apply, Pi.mul_apply, Finset.sum_apply, Function.comp_apply, Pi.pow_apply] using hy

theorem ideal_fg_of_coordinate_division [IsNoetherianRing (analyticGerms (0 : F))]
    {f : E → ℂ} (hf : AnalyticAt ℂ f z) (J : Ideal (analyticGerms z)) (hm : germOf hf ∈ J)
    (φ : (F × ℂ) ≃ E) (h0 : φ 0 = z) (hφ : AnalyticAt ℂ φ 0) (hi : AnalyticAt ℂ φ.symm z)
    (d : ℕ) (hdiv : ∀ g : F × ℂ → ℂ, AnalyticAt ℂ g 0 →
      ∃ (q : F × ℂ → ℂ) (b : ℕ → F → ℂ), AnalyticAt ℂ q 0 ∧ (∀ j, AnalyticAt ℂ (b j) 0) ∧
        ∀ᶠ y in 𝓝 (0 : F × ℂ),
          g y = f (φ y) * q y + ∑ j ∈ Finset.range d, b j y.1 * y.2 ^ j) :
    J.FG := by
  have h0' : φ.symm z = 0 := φ.symm_apply_eq.mpr h0.symm
  have hv := analyticAt_fst.comp hi
  have hv0 : (φ.symm z).1 = 0 := by rw [h0']; rfl
  have hu := analyticAt_snd.comp hi
  refine ideal_fg_of_division (germSubstitution hv hv0) (germOf hu) _ d ?_ J hm
  intro a
  obtain ⟨g, hg, rfl⟩ := analyticGerms_rep a
  obtain ⟨q, b, hq, hb, he⟩ := hdiv (g ∘ φ) (hg.comp_of_eq hφ h0)
  refine ⟨germOf (hq.comp_of_eq hi h0'), fun j => germOf (hb j),
    germOf_division hf hg (hq.comp_of_eq hi h0') hu hv hv0 hb ?_⟩
  have ht : Tendsto φ.symm (𝓝 z) (𝓝 0) := h0' ▸ hi.continuousAt.tendsto
  filter_upwards [ht.eventually he] with y hy
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hy

end LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
