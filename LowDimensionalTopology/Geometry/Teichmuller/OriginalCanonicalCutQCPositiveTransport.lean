/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.SensePreservingLocalWinding
public import LowDimensionalTopology.Geometry.Surfaces.Topology.OriginalCanonicalCut

/-!
# Quasiconformal transport of the same positive canonical cut

The interior of the actual polygon projection is injective. Positivity in
the source chart gives positive local winding; the quasiconformal local
expression and the analytic target chart transition preserve that winding.
The local winding criterion then supplies the entire positive field of the
literal composed polygon, for every original target chart.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Metric

namespace LowDimensionalTopology.Geometry.Surfaces

open HandlePresentation Auxiliary.Analysis LiZhongQC

private theorem originalCanonicalCutPlane_injOn
    {X : Type} [TopologicalSpace X] {g : ℕ}
    (e : X ≃ₜ PolygonQuotient g) :
    InjOn (originalCanonicalCutPlane e) (ball (0 : ℂ) 1) := by
  intro z hz w hw he
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hproj : projection g (HandleCW.closedDiscClamp z) =
      projection g (HandleCW.closedDiscClamp w) := e.symm.injective he
  have hclamp := HandleCW.quotient_injOn_interior g
    (show ‖(HandleCW.closedDiscClamp z).val‖ < 1 by
      rw [HandleCW.closedDiscClamp_eq_of_norm_le hz'.le]; exact hz')
    (show ‖(HandleCW.closedDiscClamp w).val‖ < 1 by
      rw [HandleCW.closedDiscClamp_eq_of_norm_le hw'.le]; exact hw') hproj
  have hval := congrArg Subtype.val hclamp
  simpa only [HandleCW.closedDiscClamp_eq_of_norm_le hz'.le,
    HandleCW.closedDiscClamp_eq_of_norm_le hw'.le] using hval

/-- A quasiconformal homeomorphism preserves positivity of the same cut,
on the exact inverse domain of every original target chart. -/
theorem originalCanonicalCutQCPositiveTransport
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (p : X)
    (D : OriginalOrientedCanonicalCut R g
      (lt_trans Nat.zero_lt_one hg) p) :
    ∀ {Y : Type} [TopologicalSpace Y] (S : ClosedRiemannSurface Y)
      (f : X ≃ₜ Y),
      (letI := R.toRiemannAtlas.toChartedSpace
       letI := S.toRiemannAtlas.toChartedSpace
       LiZhongQC.IsQCRS f) →
      ∀ c ∈ S.toRiemannAtlas.charts,
        LiZhongQC.IsSensePreserving
          (fun z => c (originalCanonicalCutPlane
            (f.symm.trans D.polygon) z))
          (Metric.ball (0 : ℂ) 1 ∩
            originalCanonicalCutPlane (f.symm.trans D.polygon) ⁻¹' c.source) := by
  intro Y _ S f hf c hc
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  obtain ⟨K, hK⟩ := hf
  let H := originalCanonicalCutPlane D.polygon
  let T : Set ℂ := ball 0 1 ∩ H ⁻¹' (f ⁻¹' c.source)
  change IsSensePreserving (fun z => c (f (H z))) T
  have hTo : IsOpen T :=
    isOpen_ball.inter (c.open_source.preimage (f.continuous.comp H.continuous))
  have hHi : InjOn H (ball 0 1) := originalCanonicalCutPlane_injOn D.polygon
  have hGc : ContinuousOn (fun z => c (f (H z))) T :=
    c.continuousOn.comp (f.continuous.comp H.continuous).continuousOn (fun _ hz => hz.2)
  have hGi : InjOn (fun z => c (f (H z))) T := by
    intro z hz w hw he
    exact hHi hz.1 hw.1 (f.injective (c.injOn hz.2 hw.2 he))
  apply isSensePreserving_of_positiveLocalWinding hTo hGc hGi
  intro z hz
  let x := H z
  let a := chartAt ℂ x
  let b := chartAt ℂ (f x)
  have hxa : x ∈ a.source := mem_chart_source ℂ x
  have hxb : f x ∈ b.source := mem_chart_source ℂ (f x)
  have ha : a ∈ R.toRiemannAtlas.charts := chart_mem_atlas ℂ x
  have hb : b ∈ S.toRiemannAtlas.charts := chart_mem_atlas ℂ (f x)
  let A : ℂ → ℂ := fun w => a (H w)
  let U : Set ℂ := ball 0 1 ∩ H ⁻¹' a.source
  have hUo : IsOpen U := isOpen_ball.inter (a.open_source.preimage H.continuous)
  have hzU : z ∈ U := ⟨hz.1, hxa⟩
  have hAc : ContinuousOn A U :=
    a.continuousOn.comp H.continuous.continuousOn (fun _ hw => hw.2)
  have hAi : InjOn A U := by
    intro v hv w hw he
    exact hHi hv.1 hw.1 (a.injOn hv.2 hw.2 he)
  have hAw : HasPositiveLocalWindingAt A z :=
    rc_hloc_of_sensePreserving hUo hAc hAi (D.positive a ha) hzU
  let B := localMapExpr f x
  let V := localMapDomain f x
  have hB : IsKQC B V K := hK.2 x
  have hAzV : A z ∈ V := by
    change a x ∈ a.target ∩ a.symm ⁻¹' (f ⁻¹' b.source)
    refine ⟨a.map_source hxa, ?_⟩
    change f (a.symm (a x)) ∈ b.source
    rw [a.left_inv hxa]
    exact hxb
  have hBw : HasPositiveLocalWindingAt B (A z) := qcl_r_hloc_of_isKQC hB hAzV
  have hBAw : HasPositiveLocalWindingAt (B ∘ A) z :=
    hAw.comp hBw hUo hzU hAc hAi hB.1 hAzV hB.2.2.1.1 hB.2.2.1.2.1
  let W : Set ℂ := U ∩ A ⁻¹' V
  have hWo : IsOpen W := hAc.isOpen_inter_preimage hUo hB.1
  have hzW : z ∈ W := ⟨hzU, hAzV⟩
  have hBAc : ContinuousOn (B ∘ A) W :=
    hB.2.2.1.1.comp (hAc.mono inter_subset_left) (fun _ hw => hw.2)
  have hBAi : InjOn (B ∘ A) W :=
    hB.2.2.1.2.1.comp (hAi.mono inter_subset_left) (fun _ hw => hw.2)
  have hBAz : (B ∘ A) z = b (f x) := by
    change b (f (a.symm (a x))) = b (f x)
    rw [a.left_inv hxa]
  let C := b.symm.trans c
  have hCc : DifferentiableOn ℂ C C.source :=
    fun w hw => ((S.toRiemannAtlas.compatible b hb c hc) w hw).differentiableAt.differentiableWithinAt
  have hBAzC : (B ∘ A) z ∈ C.source := by
    change (B ∘ A) z ∈ b.target ∩ b.symm ⁻¹' c.source
    rw [hBAz]
    refine ⟨b.map_source hxb, ?_⟩
    change b.symm (b (f x)) ∈ c.source
    rw [b.left_inv hxb]
    exact hz.2
  have hCderiv : deriv C ((B ∘ A) z) ≠ 0 :=
    deriv_ne_zero_of_injOn C.open_source hCc C.injOn hBAzC
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp hWo z hzW
  have hCBAw : HasPositiveLocalWindingAt (C ∘ (B ∘ A)) z :=
    qcl_r_transport_conformal hε (hBAc.mono hεW)
      (fun w hw hne he => hne (hBAi (hεW hw) hzW he)) hBAw
      C.open_source hBAzC hCc hCderiv
  apply hCBAw.congr_on hWo hzW
  intro w hw
  have haw : H w ∈ a.source := hw.1.2
  have hbw : f (H w) ∈ b.source := by
    have hv := hw.2.2
    change f (a.symm (a (H w))) ∈ b.source at hv
    rwa [a.left_inv haw] at hv
  change c (b.symm (b (f (a.symm (a (H w)))))) = c (f (H w))
  rw [a.left_inv haw, b.left_inv hbw]

end LowDimensionalTopology.Geometry.Surfaces
