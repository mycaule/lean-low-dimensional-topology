/-
Copyright (c) 2026 Wu Xiaobin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wu Xiaobin, the gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.SensePreservingLocalWinding

/-!
# Dense local positivity determines sense preservation

The image-quadrilateral proof retains the topological shell adapted from
Wu Xiaobin's `LiZhongQC/Ch01/S08_Compactness.lean`, pinned upstream commit
`1c0d5473c020b66ed5106331a38a61536760b9b2`, Apache-2.0. Density supplies a
positive point in each open quadrilateral, including when its boundary
meets points at which no separate local formula is available.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Metric Filter Topology
open scoped Real

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis
open LiZhongQC

/-- Positive local winding on a dense subset of an open domain suffices
for every positive quadrilateral to have a positive image. -/
theorem isSensePreserving_of_dense_positiveLocalWinding
    {f : ℂ → ℂ} {D : Set ℂ} (hDo : IsOpen D)
    (hfc : ContinuousOn f D) (hfi : InjOn f D)
    (hw : D ⊆ closure {p | HasPositiveLocalWindingAt f p}) : IsSensePreserving f D := by
  intro Q hQ
  have hUo : IsOpen upperHalf := isOpen_lt continuous_const continuous_im
  have hQdomD : Q.dom ⊆ D := fun w hw => by
    obtain ⟨v, hv, hvw⟩ := hQ (subset_closure (mem_image_of_mem _ hw))
    rw [← OnePoint.coe_injective hvw]
    exact hv
  have hfQcont : ContinuousOn f Q.dom := hfc.mono hQdomD
  have hfQinj : InjOn f Q.dom := hfi.mono hQdomD
  obtain ⟨hQJ, hQv, φQ, ΦQ, x, hφQ, hΦQ, hxcyc, hxQ⟩ := Q.isTopQuad
  have hQdomOpen : IsOpen Q.dom := hQJ.1
  have hQo : IsOpen (f '' Q.dom) := isOpen_image_of_continuousOn_injOn hQdomOpen hfQcont hfQinj
  obtain ⟨hJD, hFext, hfr⟩ := image_isJordanDomain_of_open hDo hfc hfi hQ hQo
  have hb : Bornology.IsBounded (f '' Q.dom) := by
    apply isBounded_of_extInf_notMem_closure_toExt
    intro hmem
    have hsub : closure (toExt (f '' Q.dom)) ⊆ toExt (f '' D) :=
      closure_toExt_image_subset hfc hQ subset_rfl
    obtain ⟨w, _, hw⟩ := hsub hmem
    exact OnePoint.coe_ne_infty w hw
  obtain ⟨ψ, hψ, Ψ, hΨ⟩ := exists_conformalOnto_upperHalf_of_isJordanDomain hJD hb
  have hvfr : ∀ i, (OnePoint.map f ∘ Q.vert) i ∈ frontier (toExt (f '' Q.dom)) := by
    intro i
    rw [hfr]
    exact mem_image_of_mem _ (hQv i)
  obtain ⟨ψ', Ψ', y, hψ', hΨ', hΨ'v⟩ :=
    exists_uniformizer_finite_vertices hQo hψ hΨ hvfr
  let φQinv : ℂ → ℂ := Function.invFunOn φQ Q.dom
  have hφQinvconf : IsConformalOnto φQinv upperHalf Q.dom := hφQ.symm hQdomOpen
  let g : ℂ → ℂ := ψ' ∘ f ∘ φQinv
  let ΦQinv : ExtPlane → ExtPlane := Function.invFunOn ΦQ (closure (toExt Q.dom))
  let G : ExtPlane → ExtPlane := Ψ' ∘ OnePoint.map f ∘ ΦQinv
  have hΦQinvExt : IsHomeoExtension φQinv upperHalf Q.dom ΦQinv :=
    isHomeoExtension_invFunOn hφQ hΦQ
  have hstep1 : IsHomeoExtension (f ∘ φQinv) upperHalf (f '' Q.dom)
      (OnePoint.map f ∘ ΦQinv) :=
    IsHomeoExtension.comp hFext hΦQinvExt hφQinvconf.mapsTo
  have hfφmaps : MapsTo (f ∘ φQinv) upperHalf (f '' Q.dom) :=
    fun z hz => mem_image_of_mem f (hφQinvconf.mapsTo hz)
  have hGext : IsHomeoExtension g upperHalf upperHalf G :=
    IsHomeoExtension.comp hΨ' hstep1 hfφmaps
  have hgs : g '' upperHalf = upperHalf := by
    change (ψ' ∘ (f ∘ φQinv)) '' upperHalf = upperHalf
    rw [image_comp, image_comp, hφQinvconf.2.2, hψ'.2.2]
  obtain ⟨w, hwQ⟩ := hQJ.2.1.nonempty
  obtain ⟨z₁, hz₁, hz₁w⟩ :=
    mem_closure_iff.mp (hw (hQdomD hwQ)) Q.dom hQdomOpen hwQ
  let z₀ := φQ z₁
  have hz₀mem : z₀ ∈ upperHalf := hφQ.2.2 ▸ mem_image_of_mem φQ hz₁
  have hφQinvz₀ : φQinv z₀ = z₁ := hφQ.2.1.leftInvOn_invFunOn hz₁
  have hz₁D : z₁ ∈ D := hQdomD hz₁
  have hφderiv : deriv φQinv z₀ ≠ 0 :=
    deriv_ne_zero_of_injOn hUo hφQinvconf.1 hφQinvconf.2.1 hz₀mem
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.mp hDo z₁ hz₁D
  have hpre : HasPositiveLocalWindingAt (f ∘ φQinv) z₀ :=
    qcl_r_transport_precompose hφQinvz₀ hUo hz₀mem hφQinvconf.1
      hφQinvconf.2.1 hφderiv hr (hfc.mono hrD) (hfi.mono hrD) hz₁w
  have hprec : ContinuousOn (f ∘ φQinv) upperHalf :=
    hfc.comp hφQinvconf.1.continuousOn (fun z hz => hQdomD (hφQinvconf.mapsTo hz))
  have hprei : InjOn (f ∘ φQinv) upperHalf := by
    intro z hz w hw hzw
    exact hφQinvconf.2.1 hz hw
      (hfi (hQdomD (hφQinvconf.mapsTo hz)) (hQdomD (hφQinvconf.mapsTo hw)) hzw)
  have hprez : (f ∘ φQinv) z₀ = f z₁ := congrArg f hφQinvz₀
  have hψderiv : deriv ψ' ((f ∘ φQinv) z₀) ≠ 0 := by
    rw [hprez]
    exact deriv_ne_zero_of_injOn hQo hψ'.1 hψ'.2.1 (mem_image_of_mem f hz₁)
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hUo z₀ hz₀mem
  have hloc_g : HasPositiveLocalWindingAt g z₀ :=
    qcl_r_transport_conformal hε (hprec.mono hεU)
      (fun z hz hzne he => hzne (hprei (hεU hz) hz₀mem he)) hpre hQo
      (hfφmaps hz₀mem) hψ'.1 hψderiv
  have hGxy : ∀ i, G (((x i : ℝ) : ℂ) : ExtPlane) = (((y i : ℝ) : ℂ) : ExtPlane) := by
    intro i
    change Ψ' (OnePoint.map f (ΦQinv (((x i : ℝ) : ℂ) : ExtPlane))) = _
    have hQvimem : Q.vert i ∈ closure (toExt Q.dom) := frontier_subset_closure (hQv i)
    have hcancel : ΦQinv (((x i : ℝ) : ℂ) : ExtPlane) = Q.vert i := by
      change Function.invFunOn ΦQ (closure (toExt Q.dom)) _ = _
      rw [← hxQ i]
      exact hΦQ.2.2.1.leftInvOn_invFunOn hQvimem
    rw [hcancel]
    exact hΨ'v i
  have hCyc : CyclicStrictMono y :=
    qcl_r_cyclicStrictMono_of_hloc hGext hgs hz₀mem hloc_g x hxcyc y hGxy
  exact ⟨⟨f '' Q.dom, OnePoint.map f ∘ Q.vert, hJD, hvfr,
    ψ', Ψ', y, hψ', hΨ', hCyc, hΨ'v⟩, rfl, fun _ => rfl⟩

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
