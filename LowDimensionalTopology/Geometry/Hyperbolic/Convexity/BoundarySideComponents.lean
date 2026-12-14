module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsLocalBoundary
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.AxisRegionOrientation
public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.GeneralizedModelSides
/-! Actual component action determines the axis-clock direction. A genuine
isolated boundary line and its physical side distinguish adjacent components
of the original open set. Negative orientation then derives: preserving the
actual component reverses the axis clock, and moving it to another component
preserves that clock. All neighborhoods, components, and sides are actual
sets; no direction or copy-action certificate is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Hyperbolic

theorem components_eq_of_common_boundary_axis_side
    (V : Set ℍ) (hVo : IsOpen V) (L : HalfPlaneLine) (O : Set ℍ) (hOo : IsOpen O)
    (hfront : O ∩ frontier V = O ∩ L.carrier)
    (a : ℍ) (haO : a ∈ O)
    (z₁ z₂ : V)
    (ha₁ : a ∈ closure (connectedComponentIn V z₁.val))
    (ha₂ : a ∈ closure (connectedComponentIn V z₂.val))
    (w : ℍ) (hw : w ∉ L.carrier)
    (hside₁ : connectedComponentIn V z₁.val ⊆ openHHalfPlane L w)
    (hside₂ : connectedComponentIn V z₂.val ⊆ openHHalfPlane L w) :
    connectedComponentIn V z₁.val = connectedComponentIn V z₂.val := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hOo.mem_nhds haO)
  let H := Metric.ball a ε ∩ openHHalfPlane L w
  have hHc : HConvex H := by
    intro x hx y hy u hu
    exact ⟨hConvex_metric_ball a ε x hx.1 y hy.1 hu,
      openHHalfPlane_hConvex L w hw x hx.2 y hy.2 hu⟩
  have hHfront : Disjoint H (frontier V) := by
    apply disjoint_left.mpr
    rintro u ⟨huB, huSide⟩ huF
    have huL : u ∈ L.carrier := (hfront ▸ (show u ∈ O ∩ frontier V from ⟨hball huB, huF⟩)).2
    exact connectedComponentIn_subset L.carrierᶜ w huSide huL
  have hballN : Metric.ball a ε ∈ 𝓝 a := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)
  obtain ⟨v₁, hv₁B, hv₁C⟩ := (mem_closure_iff_nhds.mp ha₁) _ hballN
  obtain ⟨v₂, hv₂B, hv₂C⟩ := (mem_closure_iff_nhds.mp ha₂) _ hballN
  have hv₁H : v₁ ∈ H := ⟨hv₁B, hside₁ hv₁C⟩
  have hv₂H : v₂ ∈ H := ⟨hv₂B, hside₂ hv₂C⟩
  have hv₁V : v₁ ∈ V := connectedComponentIn_subset V z₁.val hv₁C
  have hcover : H ⊆ V ∪ (closure V)ᶜ := by
    intro x hx
    by_cases hxV : x ∈ V
    · exact Or.inl hxV
    · right
      intro hxcl
      exact disjoint_left.mp hHfront hx (hVo.frontier_eq ▸ ⟨hxcl,hxV⟩)
  have hHV : H ⊆ V := by
    rcases hHc.isPreconnected.subset_or_subset hVo isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hcover with h | h
    · exact h
    · exact False.elim (h hv₁H (subset_closure hv₁V))
  have hHC : H ⊆ connectedComponentIn V v₁ :=
    hHc.isPreconnected.subset_connectedComponentIn hv₁H hHV
  calc
    connectedComponentIn V z₁.val = connectedComponentIn V v₁ := connectedComponentIn_eq hv₁C
    _ = connectedComponentIn V v₂ := connectedComponentIn_eq (hHC hv₂H)
    _ = connectedComponentIn V z₂.val := (connectedComponentIn_eq hv₂C).symm

theorem negative_vertical_axis_component_orientation_cases
    (g : GL (Fin 2) ℝ) (hneg : g.val.det < 0)
    (hline : (HalfPlaneLine.vertical 0).realGLMap g = HalfPlaneLine.vertical 0)
    (V : Set ℍ) (hVo : IsOpen V) (hVg : (g • ·) '' V = V) (z : V)
    (haxis : (HalfPlaneLine.vertical 0).carrier ⊆ frontier V)
    (hCcl : (HalfPlaneLine.vertical 0).carrier ⊆ closure (connectedComponentIn V z.val))
    (O : Set ℍ) (hOo : IsOpen O) (a : ℍ) (ha : a.re = 0) (haO : a ∈ O)
    (hfront : O ∩ frontier V = O ∩ (HalfPlaneLine.vertical 0).carrier) :
    (((g • ·) '' connectedComponentIn V z.val = connectedComponentIn V z.val) ∧
      ∃ c : ℝ, ∀ t : ℝ, g • imaginaryAxisParam t = imaginaryAxisParam (c - t)) ∨
    (((g • ·) '' connectedComponentIn V z.val ≠ connectedComponentIn V z.val) ∧
      ∃ c : ℝ, ∀ t : ℝ, g • imaginaryAxisParam t = imaginaryAxisParam (c + t)) := by
  let L := HalfPlaneLine.vertical 0
  let C := connectedComponentIn V z.val
  let G : ℍ ≃ₜ ℍ := (hGLIsometry g).toHomeomorph
  have hLg : (g • ·) '' L.carrier = L.carrier := by
    rw [← L.realGLMap_carrier g]
    exact congrArg HalfPlaneLine.carrier hline
  have hprobe (p : ℍ) (hp : p.re = 0) : (g • p).re = 0 := by
    have h : g • p ∈ L.carrier := hLg ▸ mem_image_of_mem (g • ·) (show p ∈ L.carrier from hp)
    exact h
  have h₁ := hprobe (metricProbe 0 1 (by norm_num)) (by norm_num [metricProbe])
  have h₂ := hprobe (metricProbe 0 2 (by norm_num)) (by norm_num [metricProbe])
  have hoff {u : ℍ} (hu : u ∈ C) : u.re ≠ 0 := by
    intro hu0
    have huf : u ∈ frontier V := haxis (show u ∈ L.carrier from hu0)
    exact (hVo.frontier_eq ▸ huf).2 (connectedComponentIn_subset V z.val hu)
  have hzC : z.val ∈ C := mem_connectedComponentIn z.property
  have hzoff : z.val ∉ L.carrier := hoff hzC
  have hCside : C ⊆ openHHalfPlane L z.val :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn hzC
      (fun _ hu => hoff hu)
  have hgzV : g • z.val ∈ V := by
    have h : g • z.val ∈ (g • ·) '' V := ⟨z.val, z.property, rfl⟩
    rwa [hVg] at h
  let z₂ : V := ⟨g • z.val, hgzV⟩
  have hCg : G '' C = connectedComponentIn V z₂.val := by
    have h := G.image_connectedComponentIn z.property
    change G '' C = connectedComponentIn (G '' V) (G z.val) at h
    rw [show G '' V = V from hVg] at h
    exact h
  have ha₂ : a ∈ closure (connectedComponentIn V z₂.val) := by
    have haL : a ∈ L.carrier := ha
    rw [← hLg] at haL
    obtain ⟨u, hu, hgu⟩ := haL
    have hga : a ∈ G '' closure C := ⟨u, hCcl hu, hgu⟩
    rw [G.image_closure, hCg] at hga
    exact hga
  rcases negative_realGL_vertical_axis_normal_forms g hneg h₁ h₂ with
    ⟨k, hk, hform⟩ | ⟨k, hk, hform⟩
  · have hsame (u : ℍ) : (g • u).re = k * u.re / Complex.normSq (u : ℂ) := by
      have he := congrArg Complex.re (hform u)
      simpa [Complex.div_re, UpperHalfPlane.coe_re] using he
    have hnorm (u : ℍ) : 0 < Complex.normSq (u : ℂ) := by
      apply Complex.normSq_pos.mpr
      intro hzero
      exact u.im_ne_zero (by simpa only [UpperHalfPlane.coe_im, Complex.zero_im] using congrArg Complex.im hzero)
    have hside₂ : connectedComponentIn V z₂.val ⊆ openHHalfPlane L z.val := by
      rw [← hCg]
      rintro u ⟨v, hvC, rfl⟩
      rcases lt_or_gt_of_ne (hoff hzC) with hzneg | hzpos
      · have hs : openHHalfPlane L z.val = {u : ℍ | u.re < 0} :=
          hReCutLt_eq_openHalfPlane 0 z.val hzneg
        have hv : v.re < 0 := by
          have h := hCside hvC
          rw [hs] at h
          exact h
        rw [hs]
        change (g • v).re < 0
        rw [hsame]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk hv) (hnorm v)
      · have hs : openHHalfPlane L z.val = {u : ℍ | 0 < u.re} :=
          openHHalfPlane_vertical_right 0 z.val hzpos
        have hv : 0 < v.re := by
          have h := hCside hvC
          rw [hs] at h
          exact h
        rw [hs]
        change 0 < (g • v).re
        rw [hsame]
        exact div_pos (mul_pos hk hv) (hnorm v)
    have hcomp : C = connectedComponentIn V z₂.val :=
      components_eq_of_common_boundary_axis_side V hVo L O hOo hfront a haO z z₂
        (hCcl ha) ha₂ z.val hzoff hCside hside₂
    have him : (g • ·) '' C = C := hCg.trans hcomp.symm
    left
    refine ⟨him, ?_⟩
    exact negative_realGL_vertical_axis_reversal_of_preconnected_region g hneg h₁ h₂ C
      isPreconnected_connectedComponentIn ⟨z.val, hzC⟩ (fun _ hu => hoff hu) him
  · have hfwd (t : ℝ) : g • imaginaryAxisParam t = imaginaryAxisParam (Real.log k + t) := by
      apply UpperHalfPlane.ext
      rw [hform]
      apply Complex.ext <;> simp [imaginaryAxisParam, Real.exp_add, Real.exp_log hk]
    right
    refine ⟨?_, Real.log k, hfwd⟩
    intro him
    obtain ⟨c, hrev⟩ := negative_realGL_vertical_axis_reversal_of_preconnected_region
      g hneg h₁ h₂ C isPreconnected_connectedComponentIn ⟨z.val, hzC⟩ (fun _ hu => hoff hu) him
    have he₀ := imaginaryAxisParam_isometry.injective ((hrev 0).symm.trans (hfwd 0))
    have he₁ := imaginaryAxisParam_isometry.injective ((hrev 1).symm.trans (hfwd 1))
    linarith

end LowDimensionalTopology.Geometry.Hyperbolic
