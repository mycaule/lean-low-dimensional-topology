/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLocalAngleBound

/-! A local quadratic minimum cannot enter and leave the same sufficiently
narrow normalized sector. This is the actual cone comparison underlying
the polygon angle bound, separated from any polygon extraction hypothesis. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology ENNReal Manifold

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

private theorem sector_native_chartAt_fun (x : UpperHalfPlane) :
    letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
    (chartAt ℂ x : UpperHalfPlane → ℂ) = UpperHalfPlane.coe := by
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  have hx := chart_mem_atlas ℂ x
  change chartAt ℂ x ∈ ({UpperHalfPlane.ofComplex.symm} :
    Set (OpenPartialHomeomorph UpperHalfPlane ℂ)) at hx
  rw [Set.mem_singleton_iff.mp hx]
  rfl

/-- Across an actual normalized zero (or a regular point, with order zero),
the two original sides of a local geodesic stay outside the strict sector
of cone angle less than π. No polygon, smooth representative or global
minimum is assumed. -/
theorem native_quadratic_localGeodesic_sector_obstruction
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (δ : Path a b),
        IsPhiGeodesicRS (qH : UpperHalfPlane → ℂ → ℂ) δ →
        ∀ u ∈ Ioo (0 : ℝ) 1, ∀ (m : ℕ) (ξ : ℂ → ℂ),
          AnalyticAt ℂ ξ (δ.extend u : ℂ) → ξ (δ.extend u : ℂ) = 0 →
          deriv ξ (δ.extend u : ℂ) ≠ 0 →
          (∀ᶠ z in 𝓝 (δ.extend u : ℂ),
            ψ z = (((m : ℂ) + 2) / 2) ^ 2 * ξ z ^ m * deriv ξ z ^ 2) →
          ∃ ε > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            u - ε < s → s < u → u < t → t < u + ε →
            ξ (δ.extend s : ℂ) ≠ 0 → ξ (δ.extend t : ℂ) ≠ 0 →
              (ξ (δ.extend t : ℂ) / ξ (δ.extend s : ℂ)).re ≤
                Real.cos (Real.pi / (((m : ℝ) + 2) / 2)) *
                  ‖ξ (δ.extend t : ℂ) / ξ (δ.extend s : ℂ)‖ := by
  let := R.t2Space
  let := R.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro hp
  let ψ := utm_liftQD (q : X → ℂ → ℂ) p
  let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  let := upperHalfNativeSurface.toRiemannAtlas.isManifold
  dsimp only
  intro a b δ hgeo u hu m ξ hξ hξ0 hξd hnormal
  let z₀ := δ.extend u
  have hchart := sector_native_chartAt_fun z₀
  have hqne : (q : X → ℂ → ℂ) ≠ 0 := fun he => hq (Subtype.ext he)
  have hHne : (qH : UpperHalfPlane → ℂ → ℂ) ≠ 0 := by
    obtain ⟨z, hz, hψz⟩ := utm_liftQD_ne q.property hqne hp
    intro he
    have hez := congrFun (congrFun he ⟨z, hz⟩) z
    change upperHalf.indicator ψ z = 0 at hez
    rw [Set.indicator_of_mem hz] at hez
    exact hψz hez
  have hξ' : AnalyticAt ℂ ξ (chartAt ℂ z₀ z₀) := by rw [hchart]; exact hξ
  have hξ0' : ξ (chartAt ℂ z₀ z₀) = 0 := by rw [hchart]; exact hξ0
  have hξd' : deriv ξ (chartAt ℂ z₀ z₀) ≠ 0 := by rw [hchart]; exact hξd
  have hnormal' : ∀ᶠ z in 𝓝 (chartAt ℂ z₀ z₀),
      (qH : UpperHalfPlane → ℂ → ℂ) z₀ z =
        (((m : ℂ) + 2) / 2) ^ 2 * ξ z ^ m * deriv ξ z ^ 2 := by
    rw [hchart]
    filter_upwards [hnormal, isOpen_upperHalf.mem_nhds z₀.im_pos] with z hz hzH
    change upperHalf.indicator ψ z = _
    rwa [Set.indicator_of_mem hzH]
  obtain ⟨W, hW, hlower⟩ :=
    s25e_surface_lower qH.property hHne z₀ m ξ hξ' hξ0' hξd' hnormal'
  obtain ⟨V, hV, hVW, hupper⟩ :=
    s25e_surface_upper qH.property hHne z₀ m ξ hξ' hξ0' hξd' hnormal' W hW
  have hnear : ∀ᶠ t in 𝓝 u, δ.extend t ∈ V :=
    δ.continuous_extend.continuousAt.eventually hV
  obtain ⟨τ, hτ, hτV⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨e, he, hshort⟩ := hgeo u (Ioo_subset_Icc_self hu)
  let ε := min e τ
  have hε : 0 < ε := lt_min he hτ
  refine ⟨ε, hε, ?_⟩
  intro s hs t ht hsnear hsu hut htnear hξs hξt
  have hdata (w : ℝ) (hw : u - ε < w ∧ w < u + ε) :
      u - e < w ∧ w < u + e ∧ δ.extend w ∈ V := by
    refine ⟨?_, ?_, hτV ?_⟩
    · linarith [min_le_left e τ]
    · linarith [min_le_left e τ]
    · rw [Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith [min_le_right e τ],
        by linarith [min_le_right e τ]⟩
  have hsV := hdata s ⟨hsnear, hsu.trans (lt_add_of_pos_right u hε)⟩
  have htV := hdata t ⟨(sub_lt_self u hε).trans hut, htnear⟩
  have huV : δ.extend u ∈ V := mem_of_mem_nhds hV
  have hc : 0 < ((m : ℝ) + 2) / 2 := by positivity
  have hdistlower (x y : UpperHalfPlane) (hx : x ∈ V) (hy : y ∈ V) :
      metricDist univ (phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m))
        (ξ (x : ℂ)) (ξ (y : ℂ)) ≤ phiDistRS (qH : UpperHalfPlane → ℂ → ℂ) x y := by
    apply le_iInf
    intro γ
    simpa only [hchart] using hlower x (hVW hx) y (hVW hy) γ
  have hleft : ENNReal.ofReal (‖ξ (δ.extend s : ℂ)‖ ^ (((m : ℝ) + 2) / 2)) ≤
      phiLengthOn (qH : UpperHalfPlane → ℂ → ℂ) δ s u := by
    rw [hshort s hs u (Ioo_subset_Icc_self hu) hsV.1 hsu (lt_add_of_pos_right u he)]
    have hl := (quadraticModel_radial_increment_le_dist m
      (ξ (δ.extend s : ℂ)) (ξ (δ.extend u : ℂ))).trans (hdistlower _ _ hsV.2.2 huV)
    simpa only [hξ0, norm_zero, Real.zero_rpow hc.ne', zero_sub,
      abs_neg, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hl
  have hright : ENNReal.ofReal (‖ξ (δ.extend t : ℂ)‖ ^ (((m : ℝ) + 2) / 2)) ≤
      phiLengthOn (qH : UpperHalfPlane → ℂ → ℂ) δ u t := by
    rw [hshort u (Ioo_subset_Icc_self hu) t ht (sub_lt_self u he) hut htV.2.1]
    have hl := (quadraticModel_radial_increment_le_dist m
      (ξ (δ.extend u : ℂ)) (ξ (δ.extend t : ℂ))).trans (hdistlower _ _ huV htV.2.2)
    simpa only [hξ0, norm_zero, Real.zero_rpow hc.ne', sub_zero,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hl
  have hlow : ENNReal.ofReal (‖ξ (δ.extend s : ℂ)‖ ^ (((m : ℝ) + 2) / 2) +
      ‖ξ (δ.extend t : ℂ)‖ ^ (((m : ℝ) + 2) / 2)) ≤
      phiLengthOn (qH : UpperHalfPlane → ℂ → ℂ) δ s t := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (add_le_add hleft hright).trans (s25i_split_ge δ hsu.le hut.le)
  by_contra! hsec
  have hupp : phiLengthOn (qH : UpperHalfPlane → ℂ → ℂ) δ s t <
      ENNReal.ofReal (‖ξ (δ.extend s : ℂ)‖ ^ (((m : ℝ) + 2) / 2) +
        ‖ξ (δ.extend t : ℂ)‖ ^ (((m : ℝ) + 2) / 2)) := by
    rw [hshort s hs t ht hsV.1 (hsu.trans hut) htV.2.1]
    obtain ⟨γ, _, hγ⟩ := hupper (δ.extend s) hsV.2.2 (δ.extend t) htV.2.2
    have hd : phiDistRS (qH : UpperHalfPlane → ℂ → ℂ) (δ.extend s) (δ.extend t) ≤
        metricDist univ (phiDensity (fun w : ℂ => (((m : ℂ) + 2) / 2) ^ 2 * w ^ m))
          (ξ (δ.extend s : ℂ)) (ξ (δ.extend t : ℂ)) := by
      apply iInf_le_of_le γ
      simpa only [hchart] using hγ
    exact hd.trans_lt (quadraticModel_dist_lt_radial_sum m hξs hξt hsec)
  exact not_lt_of_ge hlow hupp

end LowDimensionalTopology.Geometry.Teichmuller
