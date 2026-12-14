/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularRawChartMaps
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularElementaryOverlap

/-! The actual inverse charts of the two raw angular point maps have
real-SL overlap germs. The same complete cyclic fibers control two collar
charts; mixed charts use the actual elementary identity/full-dilation
germs outside the compact support. No transition certificate is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)

set_option backward.isDefEq.respectTransparency false in
/-- Two actual continuous local lifts agreeing at a point agree as germs. -/
theorem local_lifts_eventuallyEq_of_comp
    {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {p : Y → Z} (hp : IsLocalHomeomorph p) (f g : X → Y) (x : X)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hcomp : (p ∘ f) =ᶠ[𝓝 x] (p ∘ g)) (he : f x = g x) : f =ᶠ[𝓝 x] g := by
  obtain ⟨U, hU, hxU, hinj⟩ := hp.isLocallyInjective (g x)
  have hfU := hf.eventually (hU.mem_nhds (he.symm ▸ hxU))
  have hgU := hg.eventually (hU.mem_nhds hxU)
  filter_upwards [hfU, hgU, hcomp] with y hyf hyg hye
  exact hinj hyf hyg hye

set_option backward.isDefEq.respectTransparency false in
/-- The literal elementary map commutes with every positive full dilation. -/
theorem elementaryMap_logDilation_comm
    (θ : Width) (t r : ℝ) (z : ℍ) :
    elementaryMap θ t (hLogDilationSL r • z) = hLogDilationSL r • elementaryMap θ t z := by
  have he (w : ℍ) : hLogDilationSL r • w =
      (⟨Real.exp (2 * r), Real.exp_pos _⟩ : {a : ℝ // 0 < a}) • w := by
    apply UpperHalfPlane.ext
    rw [hLogDilationSL_coe, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
  rw [he, elementaryMap_pos_real_smul, ← he]

set_option backward.isDefEq.respectTransparency false in
/-- Any two genuine local inverse charts of the actual raw point maps
have an automatically produced real-SL overlap germ. All original full
period fibers and the actual marked point maps are retained. -/
theorem originalCuff_raw_inverse_charts_realSL_overlap
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (m : X ≃ₜ Y) (t : ℝ) (b c : Fin 2) (e f : OpenPartialHomeomorph Y ℍ)
    (heD : e.target ⊆ angularChartDomain (LiZhongQC.adjustProjection M.halfPlaneCover Q) s b)
    (hfD : f.target ⊆ angularChartDomain (LiZhongQC.adjustProjection M.halfPlaneCover Q) s c)
    (he : ∀ z, e.symm z = angularRawChartMap (LiZhongQC.adjustProjection M.halfPlaneCover Q) m
      (canonicalBandWidth s hs) t b z)
    (hf : ∀ z, f.symm z = angularRawChartMap (LiZhongQC.adjustProjection M.halfPlaneCover Q) m
      (canonicalBandWidth s hs) t c z)
    (x : Y) (hxE : x ∈ e.source) (hxF : x ∈ f.source) :
    ∃ B : Deck, (f : Y → ℍ) =ᶠ[𝓝 x] fun y => B • e y := by
  let := R.toRiemannAtlas.toChartedSpace
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let θ := canonicalBandWidth s hs
  have hpQ := LiZhongQC.adjustProjection_isUniformization hp Q
  let ξ : Y → ℍ := fun y => angularChartParameter θ t b (e y)
  let η : Y → ℍ := fun y => angularChartParameter θ t c (f y)
  have hξ : ContinuousAt ξ x := (angularChartParameter θ t b).continuous.continuousAt.comp (e.continuousAt hxE)
  have hη : ContinuousAt η x := (angularChartParameter θ t c).continuous.continuousAt.comp (f.continuousAt hxF)
  have hpe (y : Y) (hy : y ∈ e.source) : pQ (ξ y) = m.symm y := by
    apply m.injective
    rw [m.apply_symm_apply]
    exact (he (e y)).symm.trans (e.left_inv hy)
  have hpf (y : Y) (hy : y ∈ f.source) : pQ (η y) = m.symm y := by
    apply m.injective
    rw [m.apply_symm_apply]
    exact (hf (f y)).symm.trans (f.left_inv hy)
  have hcomp : (pQ ∘ η) =ᶠ[𝓝 x] (pQ ∘ ξ) := by
    filter_upwards [e.open_source.mem_nhds hxE, f.open_source.mem_nhds hxF] with y hye hyf
    exact (hpf y hyf).trans (hpe y hye).symm
  have hpoint : pQ (ξ x) = pQ (η x) := (hpe x hxE).trans (hpf x hxF).symm
  obtain ⟨γ, hγ, hγpoint⟩ := (hpQ.2.2.2 (ξ x) (η x)).mp hpoint
  have hnear : η =ᶠ[𝓝 x] fun y => γ • ξ y := by
    apply local_lifts_eventuallyEq_of_comp hpQ.1.isLocalHomeomorph η (fun y => γ • ξ y) x hη
      ((continuous_const_smul γ).continuousAt.comp hξ) ?_ hγpoint.symm
    filter_upwards [hcomp] with y hy
    exact hy.trans (LiZhongQC.s30a_p_smul hpQ hγ (ξ y)).symm
  fin_cases b <;> fin_cases c
  · exact ⟨γ, hnear⟩
  · have hnot : η x ∉ closedCanonicalSlopeBand s := by
      intro hh
      have heoff := heD (e.map_source hxE)
      change pQ (e x) ∉ pQ '' closedCanonicalSlopeBand s at heoff
      exact heoff ⟨η x, hh, hpoint.symm⟩
    obtain ⟨B, hB⟩ := elementaryMap_exists_realSL_germ_off_support s hs t (η x) hnot
    have hBn := hB.comp_tendsto hη
    refine ⟨B * γ, ?_⟩
    filter_upwards [hnear, hBn] with y hy hBy
    have hcancel : elementaryMap θ t (η y) = f y :=
      (elementaryMap_inverse_continuous θ t).2.2.1 (f y)
    change elementaryMap θ t (η y) = B • η y at hBy
    rw [← hcancel, hBy, hy, mul_smul]
    rfl
  · have hnotη : ξ x ∉ closedCanonicalSlopeBand s := by
      intro hh
      have hfoff := hfD (f.map_source hxF)
      change pQ (f x) ∉ pQ '' closedCanonicalSlopeBand s at hfoff
      exact hfoff ⟨ξ x, hh, hpoint⟩
    have hnot : e x ∉ closedCanonicalSlopeBand s := by
      intro hh
      exact hnotη ((elementaryMap_mem_closedCanonicalSlopeBand_iff s hs (-t) (e x)).mpr hh)
    obtain ⟨B, hB⟩ := elementaryMap_exists_realSL_germ_off_support s hs (-t) (e x) hnot
    have hBn := hB.comp_tendsto (e.continuousAt hxE)
    refine ⟨γ * B, ?_⟩
    filter_upwards [hnear, hBn] with y hy hBy
    change f y = γ • elementaryMap θ (-t) (e y) at hy
    change elementaryMap θ (-t) (e y) = B • e y at hBy
    rw [hy, hBy, mul_smul]
  · have hξS : ξ x ∈ hCanonicalRegion (hLogDilationSL s) :=
      (elementaryMap_mem_canonical_strip_iff θ (-t) s (e x)).mpr (heD (e.map_source hxE))
    have hηS : η x ∈ hCanonicalRegion (hLogDilationSL s) :=
      (elementaryMap_mem_canonical_strip_iff θ (-t) s (f x)).mpr (hfD (f.map_source hxF))
    have hcyc := originalCuff_normalized_canonical_fibers q hq hp A Q s hs hAΓ hcov hQA
    obtain ⟨n, hn⟩ := (hcyc (ξ x) hξS (η x) hηS).mp hpoint
    let B := hLogDilationSL ((n : ℝ) * s)
    have hBcan (z : ℍ) (hz : z ∈ hCanonicalRegion (hLogDilationSL s)) :
        B • z ∈ hCanonicalRegion (hLogDilationSL s) := by
      have heB : B • z = (⟨Real.exp (2 * ((n : ℝ) * s)), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • z := by
        apply UpperHalfPlane.ext
        rw [hLogDilationSL_coe, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
      rw [heB]
      exact (positive_radial_mem_canonical_strip_iff _ _ _).mpr hz
    have hBdeck (z : ℍ) (hz : z ∈ hCanonicalRegion (hLogDilationSL s)) : pQ (B • z) = pQ z :=
      ((hcyc z hz (B • z) (hBcan z hz)).mpr ⟨n, rfl⟩).symm
    have hSo : IsOpen (hCanonicalRegion (hLogDilationSL s)) := by
      rw [hCanonicalRegion_logDilation]
      exact isOpen_lt ((continuous_const.mul UpperHalfPlane.continuous_re).abs) UpperHalfPlane.continuous_im
    have hξSne := hξ.eventually (hSo.mem_nhds hξS)
    have hnearB : η =ᶠ[𝓝 x] fun y => B • ξ y := by
      apply local_lifts_eventuallyEq_of_comp hpQ.1.isLocalHomeomorph η (fun y => B • ξ y) x hη
        ((continuous_const_smul B).continuousAt.comp hξ) ?_ hn
      filter_upwards [hcomp, hξSne] with y hy hyS
      exact hy.trans (hBdeck (ξ y) hyS).symm
    refine ⟨B, ?_⟩
    filter_upwards [hnearB] with y hy
    apply (elementaryAngularHomeomorph θ (-t)).injective
    change elementaryMap θ (-t) (f y) = elementaryMap θ (-t) (B • e y)
    rw [elementaryMap_logDilation_comm]
    exact hy

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
