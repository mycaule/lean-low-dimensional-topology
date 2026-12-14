/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.LocalTangentLength
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.LocalIsometryClassification
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.AnalyticOrientation
public import LowDimensionalTopology.External.TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action

/-! Local weighted tangent preservation gives an actual hyperbolic
isometry germ. Two genuine convex balls compare forward and inverse
curve lengths. The existing native distance classification then supplies
the global real matrix, and complex differentiability fixes its orientation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped UpperHalfPlane Manifold MatrixGroups

namespace LowDimensionalTopology.Geometry.Hyperbolic

/-- A genuine local homeomorphism preserving weighted tangent norms in
both directions preserves actual point distances on a real open neighborhood. -/
theorem exists_open_dist_eq_of_local_weighted_tangent
    (e : OpenPartialHomeomorph ℍ ℍ) (D Di : ℍ → ℂ →L[ℝ] ℂ)
    (hDc : ContinuousOn D e.source) (hDic : ContinuousOn Di e.target)
    (hD : ∀ z ∈ e.source, HasFDerivAt
      (fun w : ℂ => (e (UpperHalfPlane.ofComplex w) : ℂ)) (D z) (z : ℂ))
    (hDi : ∀ z ∈ e.target, HasFDerivAt
      (fun w : ℂ => (e.symm (UpperHalfPlane.ofComplex w) : ℂ)) (Di z) (z : ℂ))
    (hspeed : ∀ z ∈ e.source, ∀ v : ℂ, ‖D z v‖ / (e z).im = ‖v‖ / z.im)
    (hspeedi : ∀ z ∈ e.target, ∀ v : ℂ, ‖Di z v‖ / (e.symm z).im = ‖v‖ / z.im)
    {x : ℍ} (hx : x ∈ e.source) :
    ∃ U : Set ℍ, IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
      ∀ z ∈ U, ∀ w ∈ U, dist (e z) (e w) = dist z w := by
  obtain ⟨r, hr, hBr⟩ := Metric.isOpen_iff.mp e.open_source x hx
  obtain ⟨s, hs, hBs⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
  let U := ball x r ∩ e ⁻¹' ball (e x) s
  have hU : IsOpen U :=
    (e.continuousOn.mono hBr).isOpen_inter_preimage isOpen_ball isOpen_ball
  have hxU : x ∈ U := ⟨mem_ball_self hr, mem_ball_self hs⟩
  refine ⟨U, hU, hxU, fun _ hz => hBr hz.1, ?_⟩
  intro z hz w hw
  have hf := dist_le_of_local_weighted_tangent (hConvex_metric_ball x r) e D
    (e.continuousOn.mono hBr) (hDc.mono hBr)
    (fun u hu => hD u (hBr hu)) (fun u hu => hspeed u (hBr hu)) hz.1 hw.1
  have hi := dist_le_of_local_weighted_tangent (hConvex_metric_ball (e x) s) e.symm Di
    (e.symm.continuousOn.mono hBs) (hDic.mono hBs)
    (fun u hu => hDi u (hBs hu)) (fun u hu => hspeedi u (hBs hu)) hz.2 hw.2
  rw [e.left_inv (hBr hz.1), e.left_inv (hBr hw.1)] at hi
  exact le_antisymm hf hi

/-- If that actual local map is complex differentiable at the anchor,
its distance germ is an original determinant-one real Mobius action. -/
theorem exists_realSL_germ_of_local_weighted_tangent
    (e : OpenPartialHomeomorph ℍ ℍ) (D Di : ℍ → ℂ →L[ℝ] ℂ)
    (hDc : ContinuousOn D e.source) (hDic : ContinuousOn Di e.target)
    (hD : ∀ z ∈ e.source, HasFDerivAt
      (fun w : ℂ => (e (UpperHalfPlane.ofComplex w) : ℂ)) (D z) (z : ℂ))
    (hDi : ∀ z ∈ e.target, HasFDerivAt
      (fun w : ℂ => (e.symm (UpperHalfPlane.ofComplex w) : ℂ)) (Di z) (z : ℂ))
    (hspeed : ∀ z ∈ e.source, ∀ v : ℂ, ‖D z v‖ / (e z).im = ‖v‖ / z.im)
    (hspeedi : ∀ z ∈ e.target, ∀ v : ℂ, ‖Di z v‖ / (e.symm z).im = ‖v‖ / z.im)
    {x : ℍ} (hx : x ∈ e.source)
    (hhol : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e x) :
    ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      (fun z : ℍ => A • z) =ᶠ[𝓝 x] e := by
  obtain ⟨U, hU, hxU, _hUs, hd⟩ :=
    exists_open_dist_eq_of_local_weighted_tangent e D Di hDc hDic hD hDi hspeed hspeedi hx
  obtain ⟨g, hg⟩ := exists_realGL_eqOn_of_dist_eq_on_open hU ⟨x, hxU⟩ e hd
  have heq : (fun z : ℍ => g • z) =ᶠ[𝓝 x] e :=
    eventually_of_mem (hU.mem_nhds hxU) hg
  have hga : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ => g • z) x :=
    hhol.congr_of_eventuallyEq heq
  have hdet := realGL_det_pos_of_mdifferentiableAt_smul g x hga
  let G : GL(2, ℝ)⁺ := ⟨g, hdet⟩
  let A := glPosToSL2R G
  refine ⟨A, ?_⟩
  have haction (z : ℍ) : A • z = g • z := by
    have hh := UpperHalfPlane.glPosToPSL2R_smul G z
    change glPosToSL2R G • z = g • z
    simpa only [glPosToPSL2R_apply, UpperHalfPlane.pslMk_smul, Subgroup.smul_def, G] using hh
  filter_upwards [heq] with z hz
  exact (haction z).trans hz

end LowDimensionalTopology.Geometry.Hyperbolic
