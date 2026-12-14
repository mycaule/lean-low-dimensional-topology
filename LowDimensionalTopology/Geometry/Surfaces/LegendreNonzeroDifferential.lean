module

public import LowDimensionalTopology.Geometry.Surfaces.OriginalLegendreConnected
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Analysis.Calculus.MeanValue

/-! The prescribed Legendre differential is nonzero in every analytic realization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric
open scoped OnePoint Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Surfaces

set_option backward.isDefEq.respectTransparency false in
/-- Openness of the actual finite projection prevents the prescribed `dz/w`
form from vanishing identically, independently of the chosen analytic atlas. -/
theorem OriginalLegendreRealization.form_ne_zero {l : LegendreParameter}
    (D : OriginalLegendreRealization l) : D.form ≠ 0 := by
  classical
  let := D.surface.t2Space
  let := D.surface.compactSpace
  let := D.surface.connectedSpace
  let := D.surface.toRiemannAtlas.toChartedSpace
  let := D.surface.toRiemannAtlas.isManifold
  intro hzero
  have hderiv (b : LegendreAffineCurve l) (hb : b.val.2 ≠ 0) :
      mfderiv 𝓘(ℂ) 𝓘(ℂ) (legendreFiniteZ l) (b : LegendreCompactCurve l) = 0 := by
    have h := D.form_eq_dz_div_w b hb
    rw [hzero] at h
    change 0 = b.val.2⁻¹ • mfderiv 𝓘(ℂ) 𝓘(ℂ) (legendreFiniteZ l)
      (b : LegendreCompactCurve l) at h
    exact (smul_eq_zero.mp h.symm).resolve_left (inv_ne_zero hb)
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset ({0, 1, l.val} : Finset ℂ)
  obtain ⟨a, ha⟩ := Legendre.projection_surjective l z
  have haw : a.val.2 ≠ 0 := by
    have hz' : z ≠ 0 ∧ z ≠ 1 ∧ z ≠ l.val := by simpa using hz
    intro hw
    have he := a.property
    change a.val.1 = z at ha
    rw [hw, ha] at he
    exact (mul_ne_zero (mul_ne_zero hz'.1 (sub_ne_zero.mpr hz'.2.1))
      (sub_ne_zero.mpr hz'.2.2)) (by simpa only [zero_pow (by decide : 2 ≠ 0)] using he.symm)
  let U : Set (LegendreCompactCurve l) :=
    ((↑) : LegendreAffineCurve l → LegendreCompactCurve l) '' {b | b.val.2 ≠ 0}
  have hU : IsOpen U := OnePoint.isOpenMap_coe _
    (isOpen_compl_singleton.preimage (continuous_snd.comp continuous_subtype_val))
  let e := chartAt ℂ (a : LegendreCompactCurve l)
  have haS : (a : LegendreCompactCurve l) ∈ e.source := mem_chart_source _ _
  have hae : e (a : LegendreCompactCurve l) ∈ e.target ∩ e.symm ⁻¹' U := by
    refine ⟨e.map_source haS, ?_⟩
    change e.symm (e (a : LegendreCompactCurve l)) ∈ U
    rw [e.left_inv haS]
    exact ⟨a, haw, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((e.isOpen_inter_preimage_symm hU).mem_nhds hae)
  let F : ℂ → ℂ := legendreFiniteZ l ∘ e.symm
  have hF (v : ℂ) (hv : v ∈ ball (e (a : LegendreCompactCurve l)) r) :
      HasFDerivAt F (0 : ℂ →L[ℂ] ℂ) v := by
    obtain ⟨b, hb, hbe⟩ := (hball hv).2
    have heinv := mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (chart_mem_atlas ℂ
      (a : LegendreCompactCurve l)) (hball hv).1
    have hd := (D.finiteZ_differentiable b).hasMFDerivAt
    rw [hderiv b hb] at hd
    rw [hbe] at hd
    simpa only [ContinuousLinearMap.zero_comp] using
      (hd.comp v heinv.hasMFDerivAt).hasFDerivAt
  obtain ⟨c, hc⟩ := isOpen_ball.exists_is_const_of_fderiv_eq_zero
    (convex_ball _ _).isPreconnected
    (fun v hv => (hF v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => (hF v hv).fderiv)
  let S : Set (LegendreAffineCurve l) :=
    ((↑) : LegendreAffineCurve l → LegendreCompactCurve l) ⁻¹'
      (e.source ∩ e ⁻¹' ball (e (a : LegendreCompactCurve l)) r)
  have hS : IsOpen S := (e.isOpen_inter_preimage isOpen_ball).preimage OnePoint.continuous_coe
  have haS' : a ∈ S := ⟨haS, mem_ball_self hr⟩
  have himage : Legendre.projection l '' S = {c} := by
    apply Set.Subset.antisymm
    · rintro v ⟨b, hb, rfl⟩
      change Legendre.projection l b = c
      have hc' := hc (e (b : LegendreCompactCurve l)) hb.2
      change legendreFiniteZ l (e.symm (e (b : LegendreCompactCurve l))) = c at hc'
      rw [e.left_inv hb.1] at hc'
      exact hc'
    · intro v hv
      have hvc : v = c := hv
      subst v
      refine ⟨a, haS', ?_⟩
      have hc' := hc (e (a : LegendreCompactCurve l)) (mem_ball_self hr)
      change legendreFiniteZ l (e.symm (e (a : LegendreCompactCurve l))) = c at hc'
      rw [e.left_inv haS] at hc'
      exact hc'
  have hsingleton := Legendre.isOpenMap_projection l S hS
  rw [himage] at hsingleton
  exact not_isOpen_singleton c hsingleton

end LowDimensionalTopology.Geometry.Surfaces
