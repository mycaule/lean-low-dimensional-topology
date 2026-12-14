/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.RegularCornerLoopOrientation
import all LowDimensionalTopology.Geometry.Teichmuller.RegularCornerLoopOrientation
public import LowDimensionalTopology.Geometry.Teichmuller.ComplexRayGermNoCusp

/-! Non-cuspidal joins of two genuinely disjoint actual quadratic sides.
The two sides may come from different paths or different original times.
Only their actual common normalizing coordinate and ray germs are used. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Complex
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller

/-- Actual disjoint side interiors and positive ray germs in one genuine
analytic coordinate exclude a cusp at their shared physical endpoint. -/
theorem actual_regular_join_no_cusp_of_normalized_rays
    {φ : ℂ → ℂ} (cL cR : ℝ → ℂ)
    (hcL : IsRegularQuadraticArc φ cL) (hcR : IsRegularQuadraticArc φ cR)
    (hjoin : cL 1 = cR 0)
    (hdis : Disjoint (cL '' Ioo (0 : ℝ) 1) (cR '' Ioo (0 : ℝ) 1))
    (ξ : ℂ → ℂ) (hξ : AnalyticAt ℂ ξ (cR 0)) (hξ0 : ξ (cR 0) = 0)
    (hξd : deriv ξ (cR 0) ≠ 0)
    (vL vR : ℂ) (hvL : ‖vL‖ = 1) (hvR : ‖vR‖ = 1)
    (hrL : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ ρ : ℝ, 0 ≤ ρ ∧ ξ (cL (1 - t)) = (ρ : ℂ) * vL)
    (hrR : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ ρ : ℝ, 0 ≤ ρ ∧ ξ (cR t) = (ρ : ℂ) * vR) :
    derivWithin cR (Icc 0 1) 0 / derivWithin cL (Icc 0 1) 1 ∈ slitPlane := by
  let f : ℝ → ℂ := fun t => cL (1 - t)
  let g : ℝ → ℂ := cR
  have hfreg : IsRegularQuadraticArc φ f := hcL.reverse.1
  have hf0 : f 0 = cR 0 := by simpa only [f, sub_zero] using hjoin
  let E := hξ.hasStrictDerivAt.hasStrictFDerivAt_equiv hξd |>.toOpenPartialHomeomorph ξ
  have hE0 : cR 0 ∈ E.source :=
    hξ.hasStrictDerivAt.hasStrictFDerivAt_equiv hξd |>.mem_toOpenPartialHomeomorph_source
  have hftendsto : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (cR 0)) := by
    have h := ((hfreg.1.continuousOn 0 ⟨le_rfl, zero_le_one⟩).mono Ioc_subset_Icc_self).tendsto
    simpa only [nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one : (0 : ℝ) < 1), hf0] using h
  have hgtendsto : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (cR 0)) := by
    have h := ((hcR.1.continuousOn 0 ⟨le_rfl, zero_le_one⟩).mono Ioc_subset_Icc_self).tendsto
    simpa only [nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] using h
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, f t ∈ E.source ∧ g t ∈ E.source :=
    (hftendsto.eventually (E.open_source.mem_nhds hE0)).and
      (hgtendsto.eventually (E.open_source.mem_nhds hE0))
  obtain ⟨r, hr, hrs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
  change 0 < r at hr
  let δ : ℝ := min r 1 / 2
  have hδ : 0 < δ := half_pos (lt_min hr zero_lt_one)
  have hδr : δ < r := (half_lt_self (lt_min hr zero_lt_one)).trans_le (min_le_left _ _)
  have hδ1 : δ < 1 := (half_lt_self (lt_min hr zero_lt_one)).trans_le (min_le_right _ _)
  have hδI : Icc (0 : ℝ) δ ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hδ1.le
  have hmap (t : ℝ) (ht : t ∈ Icc (0 : ℝ) δ) : f t ∈ E.source ∧ g t ∈ E.source := by
    by_cases ht0 : t = 0
    · subst t
      exact ⟨hf0 ▸ hE0, hE0⟩
    · exact hrs ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2.trans_lt hδr⟩
  let F : ℝ → ℂ := ξ ∘ f
  let G : ℝ → ℂ := ξ ∘ g
  have hFc : ContinuousOn F (Icc 0 δ) :=
    E.continuousOn.comp (hfreg.1.continuousOn.mono hδI) (fun t ht => (hmap t ht).1)
  have hGc : ContinuousOn G (Icc 0 δ) :=
    E.continuousOn.comp (hcR.1.continuousOn.mono hδI) (fun t ht => (hmap t ht).2)
  have hF0 : F 0 = 0 := by change ξ (f 0) = 0; rw [hf0, hξ0]
  have hG0 : G 0 = 0 := hξ0
  have hFi : InjOn F (Icc 0 δ) := by
    intro s hs t ht heq
    exact hfreg.2.1 (hδI hs) (hδI ht) (E.injOn (hmap s hs).1 (hmap t ht).1 heq)
  have hGi : InjOn G (Icc 0 δ) := by
    intro s hs t ht heq
    exact hcR.2.1 (hδI hs) (hδI ht) (E.injOn (hmap s hs).2 (hmap t ht).2 heq)
  have hFG : Disjoint (F '' Ioc 0 δ) (G '' Ioc 0 δ) := by
    apply disjoint_left.mpr
    rintro z ⟨s, hs, hsz⟩ ⟨t, ht, htz⟩
    have heq : f s = g t := E.injOn
      (hmap s (Ioc_subset_Icc_self hs)).1 (hmap t (Ioc_subset_Icc_self ht)).2
      (hsz.trans htz.symm)
    have hs' : 1 - s ∈ Ioo (0 : ℝ) 1 := by
      constructor <;> linarith only [hs.1, hs.2, hδ1]
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_lt hδ1⟩
    exact disjoint_left.mp hdis ⟨1 - s, hs', rfl⟩ ⟨t, ht', heq.symm⟩
  have hne := initial_ray_directions_ne_of_disjoint hδ hFc hGc hF0 hG0 hFi hGi hvL hvR hrL hrR hFG
  let dL := derivWithin cL (Icc 0 1) 1
  let dR := derivWithin cR (Icc 0 1) 0
  have hdL : dL ≠ 0 := hcL.2.2.1 1 ⟨zero_le_one, le_rfl⟩
  have hdR : dR ≠ 0 := hcR.2.2.1 0 ⟨le_rfl, zero_le_one⟩
  have hdf : HasDerivWithinAt f (-dL) (Icc (0 : ℝ) 1) 0 := by
    have h := (hfreg.1.differentiableOn (by simp) 0 ⟨le_rfl, zero_le_one⟩).hasDerivWithinAt
    rwa [regularArc_reverse_derivWithin hcL 0 ⟨le_rfl, zero_le_one⟩, sub_zero] at h
  have hdg : HasDerivWithinAt g dR (Icc (0 : ℝ) 1) 0 :=
    (hcR.1.differentiableOn (by simp) 0 ⟨le_rfl, zero_le_one⟩).hasDerivWithinAt
  have hdF : HasDerivWithinAt F (-dL * deriv ξ (cR 0)) (Icc (0 : ℝ) 1) 0 := by
    simpa only [F, Function.comp_def, smul_eq_mul] using
      hξ.hasStrictDerivAt.hasDerivAt.scomp_hasDerivWithinAt_of_eq 0 hdf hf0.symm
  have hdG : HasDerivWithinAt G (dR * deriv ξ (cR 0)) (Icc (0 : ℝ) 1) 0 := by
    simpa only [G, g, Function.comp_def, smul_eq_mul] using
      hξ.hasStrictDerivAt.hasDerivAt.scomp_hasDerivWithinAt 0 hdg
  obtain ⟨k, hk, hdk⟩ := initial_ray_derivative_positive hdF hF0
    (mul_ne_zero (neg_ne_zero.mpr hdL) hξd) hvL hrL
  obtain ⟨l, hl, hdl⟩ := initial_ray_derivative_positive hdG hG0
    (mul_ne_zero hdR hξd) hvR hrR
  have hslit := neg_div_mem_slitPlane_of_distinct_positive_rays hk hl hvL hvR hne hdk hdl
  rw [neg_mul, neg_div_neg_eq, mul_div_mul_right _ _ hξd] at hslit
  exact hslit

end LowDimensionalTopology.Geometry.Teichmuller
