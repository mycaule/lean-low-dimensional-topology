/-
Copyright (c) 2026 Wu Xiaobin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wu Xiaobin, the gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.External.LiZhongQC.Lemmas.RingCharacterization

/-!
# Positive local winding and sense preservation

The image-quadrilateral construction adapts the topological shell of Wu
Xiaobin's `qcl_r_exists_image_quad` from
`LiZhongQC/Ch01/S08_Compactness.lean`, pinned upstream commit
`1c0d5473c020b66ed5106331a38a61536760b9b2`, Apache-2.0. The convergence argument
is replaced by the existing local-winding and conformal-transport theorems.
The composition lemma uses the same source's proved arbitrary-loop transport.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Metric Filter Topology
open scoped Real

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis

open LiZhongQC

/-- Every sufficiently small positively parametrized circle has image
winding one about the image of its centre. -/
def HasPositiveLocalWindingAt (f : ℂ → ℂ) (p : ℂ) : Prop :=
  ∃ r > 0, ∀ ρ : ℝ, 0 < ρ → ρ < r → ∀ L : ℝ → ℂ,
    ContinuousOn L (Icc 0 1) →
    (∀ t ∈ Icc (0 : ℝ) 1,
      Complex.exp (L t) = f (p + ρ * Complex.exp (2 * π * I * t)) - f p) →
    L 1 - L 0 = 2 * π * I

private theorem windingCircle_dist (p : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    dist (p + ρ * Complex.exp (2 * π * I * t)) p = ρ := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_exp]
  simp [abs_of_pos hρ]

/-- Positive local winding depends only on the map in a neighborhood of
the specified point. -/
theorem HasPositiveLocalWindingAt.congr_on
    {f g : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (hf : HasPositiveLocalWindingAt f p) (hU : IsOpen U) (hp : p ∈ U)
    (heq : EqOn f g U) : HasPositiveLocalWindingAt g p := by
  obtain ⟨r, hr, hw⟩ := hf
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU p hp
  refine ⟨min r ε, lt_min hr hε, ?_⟩
  intro ρ hρ hρmin L hL hLe
  apply hw ρ hρ (hρmin.trans_le (min_le_left _ _)) L hL
  intro t ht
  have hcircle : p + ρ * Complex.exp (2 * π * I * t) ∈ U := by
    apply hεU
    rw [Metric.mem_ball, windingCircle_dist p hρ t]
    exact hρmin.trans_le (min_le_right _ _)
  rw [heq hcircle, heq hp]
  exact hLe t ht

/-- Local positive winding is preserved by composition of local
homeomorphisms, using winding transport for arbitrary small loops. -/
theorem HasPositiveLocalWindingAt.comp
    {f g : ℂ → ℂ} {p : ℂ} {U V : Set ℂ}
    (hf : HasPositiveLocalWindingAt f p) (hg : HasPositiveLocalWindingAt g (f p))
    (hU : IsOpen U) (hp : p ∈ U) (hfc : ContinuousOn f U) (hfi : InjOn f U)
    (hV : IsOpen V) (hfp : f p ∈ V) (hgc : ContinuousOn g V) (hgi : InjOn g V) :
    HasPositiveLocalWindingAt (g ∘ f) p := by
  obtain ⟨rF, hrF, hFw⟩ := hf
  obtain ⟨rG, hrG, hGw⟩ := hg
  obtain ⟨εV, hεV, hεVV⟩ := Metric.isOpen_iff.mp hV (f p) hfp
  let r := min (εV / 2) (rG / 2)
  have hr : 0 < r := lt_min (half_pos hεV) (half_pos hrG)
  have hrV : closedBall (f p) r ⊆ V :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hεV))).trans hεVV
  have hrG' : r < rG := (min_le_right _ _).trans_lt (half_lt_self hrG)
  obtain ⟨δ, hδ, hδmap⟩ :=
    Metric.continuousAt_iff.mp (hfc.continuousAt (hU.mem_nhds hp)) r hr
  obtain ⟨εU, hεU, hεUU⟩ := Metric.isOpen_iff.mp hU p hp
  refine ⟨min rF (min δ εU), lt_min hrF (lt_min hδ hεU), ?_⟩
  intro ρ hρ hρmin L hL hLe
  have hρF : ρ < rF := hρmin.trans_le (min_le_left _ _)
  have hρδ : ρ < δ := hρmin.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρU : ρ < εU := hρmin.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let α : ℝ → ℂ := fun t => f (p + ρ * Complex.exp (2 * π * I * t))
  have hcircle (t : ℝ) : p + ρ * Complex.exp (2 * π * I * t) ∈ U := by
    apply hεUU
    rw [Metric.mem_ball, windingCircle_dist p hρ t]
    exact hρU
  have hαc : ContinuousOn α (Icc 0 1) :=
    hfc.comp (by fun_prop) (fun t _ => hcircle t)
  have hαne (t : ℝ) : α t ≠ f p := by
    intro he
    have hc := hfi (hcircle t) hp he
    have hd := windingCircle_dist p hρ t
    rw [hc, dist_self] at hd
    exact hρ.ne' hd.symm
  have hαr (t : ℝ) : α t ∈ closedBall (f p) r :=
    mem_closedBall.mpr (hδmap (by rw [windingCircle_dist p hρ t]; exact hρδ)).le
  have hαper : α 1 = α 0 := by simp [α]
  obtain ⟨M, hM, hMe⟩ := exists_continuousOn_log_lift hαc (fun t _ => hαne t)
  have hMw : M 1 - M 0 = 2 * π * I := hFw ρ hρ hρF M hM hMe
  exact qcl_w_lift_change_eq_of_injOn hV hr hrV hgc hgi
    (fun s hs hsr => hGw s hs (hsr.trans_lt hrG')) hαc hαper
    (fun t _ => hαr t) (fun t _ => hαne t) hM hL hMe hLe hMw

/-- A continuous injective plane map with positive local winding preserves
the positive order of every quadrilateral in its open domain. -/
theorem isSensePreserving_of_positiveLocalWinding
    {f : ℂ → ℂ} {D : Set ℂ} (hDo : IsOpen D)
    (hfc : ContinuousOn f D) (hfi : InjOn f D)
    (hw : ∀ p ∈ D, HasPositiveLocalWindingAt f p) : IsSensePreserving f D := by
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
  obtain ⟨z₁, hz₁⟩ := hQJ.2.1.nonempty
  let z₀ := φQ z₁
  have hz₀mem : z₀ ∈ upperHalf := hφQ.2.2 ▸ mem_image_of_mem φQ hz₁
  have hφQinvz₀ : φQinv z₀ = z₁ := hφQ.2.1.leftInvOn_invFunOn hz₁
  have hz₁D : z₁ ∈ D := hQdomD hz₁
  have hφderiv : deriv φQinv z₀ ≠ 0 :=
    deriv_ne_zero_of_injOn hUo hφQinvconf.1 hφQinvconf.2.1 hz₀mem
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.mp hDo z₁ hz₁D
  have hpre : HasPositiveLocalWindingAt (f ∘ φQinv) z₀ :=
    qcl_r_transport_precompose hφQinvz₀ hUo hz₀mem hφQinvconf.1
      hφQinvconf.2.1 hφderiv hr (hfc.mono hrD) (hfi.mono hrD) (hw z₁ hz₁D)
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
