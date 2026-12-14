/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLocalSectorObstruction
public import LowDimensionalTopology.Geometry.Teichmuller.ActualRegularQuadraticArc

/-! The actual regular sides of a local quadratic geodesic have no cusp
at a common original time. Their nonzero endpoint velocities are compared
in the same actual normalizing coordinate, without a polygon hypothesis. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology ENNReal Manifold

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

private theorem strict_sector_of_non_slit_ratio
    {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0) {θ : ℝ}
    (hθ : 0 < θ) (hθπ : θ ≤ Real.pi) (hnot : w / v ∉ Complex.slitPlane) :
    Real.cos θ * ‖-v / w‖ < (-v / w).re := by
  have hz : w / v ≠ 0 := div_ne_zero hw hv
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hnot
  have hrez : (w / v).re < 0 := by
    apply lt_of_le_of_ne hnot.1
    intro he
    apply hz
    exact Complex.ext he hnot.2
  have heq : -v / w = -(w / v)⁻¹ := by field_simp
  have hreal : (-v / w).im = 0 := by
    rw [heq, Complex.neg_im, Complex.inv_im, hnot.2]
    simp
  have hpos : 0 < (-v / w).re := by
    rw [heq, Complex.neg_re, Complex.inv_re]
    exact neg_pos.mpr (div_neg_of_neg_of_pos hrez (Complex.normSq_pos.mpr hz))
  have hnorm : ‖-v / w‖ = (-v / w).re := by
    have hcoe : -v / w = (((-v / w).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hreal]
    conv_lhs => rw [hcoe, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  have hcos : Real.cos θ < 1 := by
    simpa only [Real.cos_zero] using
      Real.cos_lt_cos_of_nonneg_of_le_pi (show (0 : ℝ) ≤ 0 from le_rfl) hθπ hθ
  rw [hnorm]
  nlinarith [mul_lt_mul_of_pos_right hcos hpos]

/-- A strict sector obstruction for the original path excludes a cusp in
any two regular sides with exact increasing original clocks. -/
theorem actual_regular_corner_no_cusp_of_sector_obstruction
    {a b : UpperHalfPlane} {φ : ℂ → ℂ} (γ : Path a b)
    (cL cR : ℝ → ℂ) (hcL : IsRegularQuadraticArc φ cL)
    (hcR : IsRegularQuadraticArc φ cR)
    (σL σR : unitInterval → unitInterval)
    (hσL : Continuous σL) (hσR : Continuous σR)
    (hmL : StrictMono σL) (hmR : StrictMono σR)
    (u : unitInterval) (hLend : σL 1 = u) (hRstart : σR 0 = u)
    (hpointL : ∀ v : unitInterval, cL (v : ℝ) = (γ (σL v) : ℂ))
    (hpointR : ∀ v : unitInterval, cR (v : ℝ) = (γ (σR v) : ℂ))
    (ξ : ℂ → ℂ) {d : ℂ} (hξ : HasDerivAt ξ d (γ u : ℂ))
    (hξ0 : ξ (γ u : ℂ) = 0) (hd : d ≠ 0)
    {θ : ℝ} (hθ : 0 < θ) (hθπ : θ ≤ Real.pi)
    (hobstruction : ∃ ε > 0,
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        (u : ℝ) - ε < s → s < u → (u : ℝ) < t → t < (u : ℝ) + ε →
        ξ (γ.extend s : ℂ) ≠ 0 → ξ (γ.extend t : ℂ) ≠ 0 →
          (ξ (γ.extend t : ℂ) / ξ (γ.extend s : ℂ)).re ≤
            Real.cos θ * ‖ξ (γ.extend t : ℂ) / ξ (γ.extend s : ℂ)‖) :
    derivWithin cR (Icc 0 1) 0 / derivWithin cL (Icc 0 1) 1 ∈ Complex.slitPlane := by
  let v := derivWithin cL (Icc 0 1) 1
  let w := derivWithin cR (Icc 0 1) 0
  have hv : v ≠ 0 := hcL.2.2.1 1 ⟨zero_le_one, le_rfl⟩
  have hw : w ≠ 0 := hcR.2.2.1 0 ⟨le_rfl, zero_le_one⟩
  have hL1 : cL 1 = (γ u : ℂ) := by simpa [hLend] using hpointL 1
  have hR0 : cR 0 = (γ u : ℂ) := by simpa [hRstart] using hpointR 0
  have hdcL : HasDerivWithinAt cL v (Icc (0 : ℝ) 1) 1 :=
    (hcL.1.differentiableOn (by simp) 1 ⟨zero_le_one, le_rfl⟩).hasDerivWithinAt
  have hdcR : HasDerivWithinAt cR w (Icc (0 : ℝ) 1) 0 :=
    (hcR.1.differentiableOn (by simp) 0 ⟨le_rfl, zero_le_one⟩).hasDerivWithinAt
  have hdL : HasDerivWithinAt (fun t => ξ (cL t)) (v * d) (Icc (0 : ℝ) 1) 1 := by
    simpa only [Function.comp_def, smul_eq_mul] using
      hξ.scomp_hasDerivWithinAt_of_eq 1 hdcL hL1.symm
  have hdR : HasDerivWithinAt (fun t => ξ (cR t)) (w * d) (Icc (0 : ℝ) 1) 0 := by
    simpa only [Function.comp_def, smul_eq_mul] using
      hξ.scomp_hasDerivWithinAt_of_eq 0 hdcR hR0.symm
  by_contra hnot
  have hsec : Real.cos θ * ‖-(v * d) / (w * d)‖ < (-(v * d) / (w * d)).re := by
    rw [← neg_mul, mul_div_mul_right _ _ hd]
    exact strict_sector_of_non_slit_ratio hv hw hθ hθπ hnot
  obtain ⟨e, he, he1, hsector⟩ := complex_corner_values_in_sector hdR hdL
    (by rw [hR0, hξ0]) (by rw [hL1, hξ0]) (mul_ne_zero hw hd) (mul_ne_zero hv hd) hsec
  obtain ⟨ε, hε, hobs⟩ := hobstruction
  let CL : ℝ → ℝ := fun t => (σL (projIcc 0 1 zero_le_one t) : ℝ)
  let CR : ℝ → ℝ := fun t => (σR (projIcc 0 1 zero_le_one t) : ℝ)
  have hCL : Continuous CL := continuous_subtype_val.comp (hσL.comp continuous_projIcc)
  have hCR : Continuous CR := continuous_subtype_val.comp (hσR.comp continuous_projIcc)
  have hCL1 : CL 1 = (u : ℝ) := by
    dsimp only [CL]
    rw [projIcc_of_mem zero_le_one (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)]
    exact congrArg (fun z : unitInterval => (z : ℝ)) hLend
  have hCR0 : CR 0 = (u : ℝ) := by
    dsimp only [CR]
    rw [projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)]
    exact congrArg (fun z : unitInterval => (z : ℝ)) hRstart
  have hLnear : ∀ᶠ t in 𝓝[<] (1 : ℝ), |CL t - (u : ℝ)| < ε := by
    have hn := hCL.continuousAt.tendsto.eventually
      (Ioo_mem_nhds (show (u : ℝ) - ε < CL 1 by rw [hCL1]; linarith)
        (show CL 1 < (u : ℝ) + ε by rw [hCL1]; linarith))
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with t ht
    exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hRnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), |CR t - (u : ℝ)| < ε := by
    have hn := hCR.continuousAt.tendsto.eventually
      (Ioo_mem_nhds (show (u : ℝ) - ε < CR 0 by rw [hCR0]; linarith)
        (show CR 0 < (u : ℝ) + ε by rw [hCR0]; linarith))
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with t ht
    exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hLp : ∀ᶠ p : ℝ in 𝓝[<] 1, p ∈ Ioo (1 - e) 1 := Ioo_mem_nhdsLT (sub_lt_self 1 he)
  have hRp : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 e := Ioo_mem_nhdsGT he
  obtain ⟨p, hp, hpnear⟩ := (hLp.and hLnear).exists
  obtain ⟨r, hr, hrnear⟩ := (hRp.and hRnear).exists
  have hpI : p ∈ Icc (0 : ℝ) 1 := ⟨(sub_nonneg.mpr he1).trans hp.1.le, hp.2.le⟩
  have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le.trans he1⟩
  let s := σL ⟨p, hpI⟩
  let t := σR ⟨r, hrI⟩
  have hsu : s < u := (hmL (show (⟨p, hpI⟩ : unitInterval) < 1 from hp.2)).trans_eq hLend
  have hut : u < t := hRstart ▸ hmR (show (0 : unitInterval) < ⟨r, hrI⟩ from hr.1)
  have hsnear : (u : ℝ) - ε < s := by
    have hh := (abs_lt.mp hpnear).1
    simpa only [CL, projIcc_of_mem zero_le_one hpI] using (show (u : ℝ) - ε < CL p by linarith)
  have htnear : (t : ℝ) < (u : ℝ) + ε := by
    have hh := (abs_lt.mp hrnear).2
    simpa only [CR, projIcc_of_mem zero_le_one hrI] using (show CR r < (u : ℝ) + ε by linarith)
  obtain ⟨hrne, hpne, hstrict⟩ := hsector p hp r hr
  have hsval : ξ (γ.extend (s : ℝ) : ℂ) = ξ (cL p) := by
    rw [γ.extend_apply s.property]
    exact congrArg ξ (hpointL ⟨p, hpI⟩).symm
  have htval : ξ (γ.extend (t : ℝ) : ℂ) = ξ (cR r) := by
    rw [γ.extend_apply t.property]
    exact congrArg ξ (hpointR ⟨r, hrI⟩).symm
  have hle := hobs (s : ℝ) s.property (t : ℝ) t.property hsnear hsu hut htnear
    (by rwa [hsval]) (by rwa [htval])
  rw [hsval, htval] at hle
  exact not_lt_of_ge hle (complex_strict_sector_div_swap hrne hpne hstrict)

private theorem noCusp_native_chartAt_fun (x : UpperHalfPlane) :
    letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
    (chartAt ℂ x : UpperHalfPlane → ℂ) = UpperHalfPlane.coe := by
  let := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
  have hx := chart_mem_atlas ℂ x
  change chartAt ℂ x ∈ ({UpperHalfPlane.ofComplex.symm} :
    Set (OpenPartialHomeomorph UpperHalfPlane ℂ)) at hx
  rw [Set.mem_singleton_iff.mp hx]
  rfl

/-- Every pair of actual regular sides on the two sides of an interior
original time has non-cuspidal tangent ratio. -/
theorem native_quadratic_localGeodesic_actual_corner_no_cusp
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : UpperHalfPlane → X} :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ hp : IsUniformization Γ p,
      let ψ := utm_liftQD (q : X → ℂ → ℂ) p
      let qH := upperHalfNativeQuadratic ψ (utm_liftQD_differentiableOn q.property hp)
      letI := upperHalfNativeSurface.toRiemannAtlas.toChartedSpace
      ∀ {a b : UpperHalfPlane} (γ : Path a b),
        IsPhiGeodesicRS (qH : UpperHalfPlane → ℂ → ℂ) γ →
        ∀ cL cR : ℝ → ℂ, IsRegularQuadraticArc ψ cL → IsRegularQuadraticArc ψ cR →
        ∀ σL σR : unitInterval → unitInterval,
          Continuous σL → Continuous σR → StrictMono σL → StrictMono σR →
          ∀ u : unitInterval, σL 1 = u → σR 0 = u →
            (∀ v : unitInterval, cL (v : ℝ) = (γ (σL v) : ℂ)) →
            (∀ v : unitInterval, cR (v : ℝ) = (γ (σR v) : ℂ)) →
              derivWithin cR (Icc 0 1) 0 / derivWithin cL (Icc 0 1) 1 ∈ Complex.slitPlane := by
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
  intro a b γ hgeo cL cR hcL hcR σL σR hσL hσR hmL hmR u hLend hRstart hpointL hpointR
  have hu0 : (0 : ℝ) < u :=
    (σL 0).property.1.trans_lt (show (σL 0 : ℝ) < u from (hmL zero_lt_one).trans_eq hLend)
  have hu1 : (u : ℝ) < 1 :=
    (show (u : ℝ) < σR 1 from hRstart ▸ hmR zero_lt_one).trans_le (σR 1).property.2
  have hqne : (q : X → ℂ → ℂ) ≠ 0 := fun he => hq (Subtype.ext he)
  have hHne : (qH : UpperHalfPlane → ℂ → ℂ) ≠ 0 := by
    obtain ⟨z, hz, hψz⟩ := utm_liftQD_ne q.property hqne hp
    intro he
    have hez := congrFun (congrFun he ⟨z, hz⟩) z
    change upperHalf.indicator ψ z = 0 at hez
    rw [Set.indicator_of_mem hz] at hez
    exact hψz hez
  obtain ⟨m, ξ, hξ, hξ0, hξd, hnormal⟩ := s25e_natural_chart qH.property hHne (γ u)
  have hchart := noCusp_native_chartAt_fun (γ u)
  rw [hchart] at hξ hξ0 hξd hnormal
  have hnormalψ : ∀ᶠ z in 𝓝 (γ u : ℂ),
      ψ z = (((m : ℂ) + 2) / 2) ^ 2 * ξ z ^ m * deriv ξ z ^ 2 := by
    filter_upwards [hnormal, isOpen_upperHalf.mem_nhds (γ u).im_pos] with z hz hzH
    change upperHalf.indicator ψ z = _ at hz
    rwa [Set.indicator_of_mem hzH] at hz
  have hθ : 0 < Real.pi / (((m : ℝ) + 2) / 2) := div_pos Real.pi_pos (by positivity)
  have hθπ : Real.pi / (((m : ℝ) + 2) / 2) ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) m, Real.pi_pos]
  apply actual_regular_corner_no_cusp_of_sector_obstruction γ cL cR hcL hcR σL σR
    hσL hσR hmL hmR u hLend hRstart hpointL hpointR ξ
    hξ.hasStrictDerivAt.hasDerivAt hξ0 hξd hθ hθπ
  have h := native_quadratic_localGeodesic_sector_obstruction R q hq hp γ hgeo
    (u : ℝ) ⟨hu0, hu1⟩ m ξ
    (by rwa [γ.extend_apply u.property]) (by rwa [γ.extend_apply u.property])
    (by rwa [γ.extend_apply u.property]) (by rwa [γ.extend_apply u.property])
  simpa only [γ.extend_apply u.property] using h

end LowDimensionalTopology.Geometry.Teichmuller
