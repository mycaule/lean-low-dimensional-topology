/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalCanonicalCutQCPositiveTransport
import all LowDimensionalTopology.Geometry.Teichmuller.OriginalCanonicalCutQCPositiveTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ChartwiseRectifiability

/-! The original positive polygon cut lifts positively through any actual
analytic half-plane covering sheet. The sheet inverse is proved analytic
in the original charts; neither positivity nor smoothness of the lifted
cut is assumed. Uses the credited LiZhongQC local winding transport API. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open HandlePresentation Auxiliary.Analysis LiZhongQC

/-- Positive local winding of the literal cut lifted through a given
actual covering sheet, at every interior point lying in its target. -/
theorem originalCanonicalCut_sheet_positiveLocalWinding
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} {hg : 0 < g} {p : X}
    (D : OriginalOrientedCanonicalCut R g hg p)
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (q : OpenPartialHomeomorph ℍ X)
    (hq : ∀ u ∈ q.source, q u = M.halfPlaneCover u)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hzq : originalCanonicalCutPlane D.polygon z ∈ q.target) :
    HasPositiveLocalWindingAt
      (fun w => (q.symm (originalCanonicalCutPlane D.polygon w) : ℂ)) z := by
  let := R.toRiemannAtlas.toChartedSpace
  let H := originalCanonicalCutPlane D.polygon
  let x := H z
  let u := q.symm x
  let a := chartAt ℂ u
  let c := chartAt ℂ x
  have ha : a ∈ (RiemannAtlas.ofManifold ℍ).charts := chart_mem_atlas ℂ u
  have hc : c ∈ R.toRiemannAtlas.charts := chart_mem_atlas ℂ x
  have hxc : x ∈ c.source := mem_chart_source ℂ x
  have hacoe (v : ℍ) : a v = (v : ℂ) := rfl
  have hasource (v : ℍ) : v ∈ a.source := by change v ∈ (univ : Set ℍ); trivial
  have huq : u ∈ q.source := q.map_target hzq
  have hqu : q u = x := q.right_inv hzq
  let P := a.symm.trans (q.trans c)
  have hsub : P.source ⊆ riemannChartMapDomain a M.halfPlaneCover c := by
    intro w hw
    change w ∈ a.target ∧ a.symm w ∈ q.source ∧ q (a.symm w) ∈ c.source at hw
    refine ⟨hw.1, ?_⟩
    change M.halfPlaneCover (a.symm w) ∈ c.source
    rw [← hq _ hw.2.1]
    exact hw.2.2
  have hP : AnalyticOnNhd ℂ P P.source := by
    apply AnalyticOnNhd.congr P.open_source
      ((M.halfPlaneCover_analytic.2 a ha c hc).mono hsub)
    intro w hw
    change w ∈ a.target ∧ a.symm w ∈ q.source ∧ q (a.symm w) ∈ c.source at hw
    change c (M.halfPlaneCover (a.symm w)) = c (q (a.symm w))
    rw [hq _ hw.2.1]
  have hauP : a u ∈ P.source := by
    change a u ∈ a.target ∧ a.symm (a u) ∈ q.source ∧ q (a.symm (a u)) ∈ c.source
    rw [a.left_inv (hasource u), hqu]
    exact ⟨a.map_source (hasource u), huq, hxc⟩
  have hPau : P (a u) = c x := by
    change c (q (a.symm (a u))) = c x
    rw [a.left_inv (hasource u), hqu]
  have hcx : c x ∈ P.target := by rw [← hPau]; exact P.map_source hauP
  have hPi : DifferentiableOn ℂ P.symm P.target :=
    fun w hw => (openPartialHomeomorph_analytic_inverse P hP w hw).differentiableAt.differentiableWithinAt
  let A : ℂ → ℂ := fun w => c (H w)
  let U : Set ℂ := ball 0 1 ∩ H ⁻¹' c.source
  have hUo : IsOpen U := isOpen_ball.inter (c.open_source.preimage H.continuous)
  have hzU : z ∈ U := ⟨hz, hxc⟩
  have hAc : ContinuousOn A U :=
    c.continuousOn.comp H.continuous.continuousOn (fun _ hw => hw.2)
  have hAi : InjOn A U := by
    intro v hv w hw he
    exact originalCanonicalCutPlane_injOn D.polygon hv.1 hw.1 (c.injOn hv.2 hw.2 he)
  have hAw : HasPositiveLocalWindingAt A z :=
    rc_hloc_of_sensePreserving hUo hAc hAi (D.positive c hc) hzU
  have hd : deriv P.symm (A z) ≠ 0 :=
    deriv_ne_zero_of_injOn P.open_target hPi P.symm.injOn hcx
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hUo z hzU
  have hBA : HasPositiveLocalWindingAt (P.symm ∘ A) z :=
    qcl_r_transport_conformal hε (hAc.mono hεU)
      (fun w hw hne he => hne (hAi (hεU hw) hzU he)) hAw P.open_target hcx hPi hd
  apply hBA.congr_on hUo hzU
  intro w hw
  change a (q.symm (c.symm (c (H w)))) = (q.symm (H w) : ℂ)
  rw [c.left_inv hw.2, hacoe]

end LowDimensionalTopology.Geometry.Surfaces
