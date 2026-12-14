/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredChartOrientation

/-! Positive orientation of a small restriction of any topological plane chart. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.Measured
open Surfaces Filter
open TauCeti CategoryTheory

open Metric Complex


variable {X : Type} [TopologicalSpace X]

theorem orient_in_closedBall [T2Space X] [ChartedSpace ℂ X]
    (o : HomologicalOrientation X ℂ 2) (e : OpenPartialHomeomorph X ℂ)
    {p : X} (hp : p ∈ e.source) {r : ℝ} (hr : 0 < r)
    (hs : closedBall (e p) r ⊆ e.target)
    (he : e.localOrientationOfOrientedChart hp basisOneI.orientation finrank_real_complex = o p)
    {x : X} (hx : x ∈ e.source) (hxe : e x ∈ ball (e p) r) :
    e.localOrientationOfOrientedChart hx basisOneI.orientation finrank_real_complex = o x := by
  let K := closedBall (e p) r
  have hpath : IsPathConnected (e.symm '' K) :=
    ((convex_closedBall _ _).isPathConnected ⟨_, mem_closedBall_self hr.le⟩).image'
      (e.continuousOn_symm.mono hs)
  obtain ⟨γ, hγ⟩ := hpath.joinedIn p ⟨_, mem_closedBall_self hr.le, e.left_inv hp⟩
    x ⟨_, ball_subset_closedBall hxe, e.left_inv hx⟩
  have hg := e.localOrientationTransport_localOrientationOfOrientedChart basisOneI.orientation
    finrank_real_complex (convex_closedBall _ _) (isCompact_closedBall _ _) hs γ hγ hp hx
  rw [he] at hg
  exact hg.symm.trans (o.localOrientationTransport_apply _)

theorem exists_positive_chart_restriction (R : ClosedRiemannSurface X)
    (e : OpenPartialHomeomorph X ℂ) (p : X) (hp : p ∈ e.source) :
    ∃ (U : Set X) (hU : IsOpen U), p ∈ U ∧ U ⊆ e.source ∧
      (PositiveChart R (e.restrOpen U hU) ∨
        PositiveChart R ((e.restrOpen U hU).transHomeomorph conjCLE.toHomeomorph)) := by
  let := R.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  let o := R.toRiemannSurface.complexHomologicalOrientation
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (e.open_target.mem_nhds (e.map_source hp))
  let U := e.source ∩ e ⁻¹' ball (e p) r
  have hU : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
  let b := e.restrOpen U hU
  refine ⟨U, hU, ⟨hp, mem_ball_self hr⟩, inter_subset_left, ?_⟩
  let θ := e.localOrientationOfOrientedChart hp basisOneI.orientation finrank_real_complex
  have hsign : θ = o p ∨ θ = -o p := by
    rcases IsLocalOrientation.eq_or_eq_neg
      (singularHomologyComplSingletonIsoOfOrientation _ e hp basisOneI.orientation
        finrank_real_complex) (o p).property θ.property with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  rcases hsign with h | h
  · left
    intro x hx
    have hxe : x ∈ e.source := hx.1
    have hd : HasFDerivAt (b ∘ e.symm) (ContinuousLinearMap.id ℝ ℂ) (e x) := by
      refine (hasFDerivAt_id _).congr_of_eventuallyEq ?_
      filter_upwards [e.open_target.mem_nhds (e.map_source hxe)] with z hz
      exact e.right_inv hz
    have hdet : (ContinuousLinearMap.id ℝ ℂ).det = 1 := by
      change LinearMap.det (LinearMap.id (M := ℂ) (R := ℝ)) = 1
      exact LinearMap.det_id
    have heq := e.coe_localOrientationOfOrientedChart_eq_sign_det_smul basisOneI.orientation
      finrank_real_complex b hxe hx hd (by rw [hdet]; exact one_ne_zero)
    apply Subtype.ext
    rw [orient_in_closedBall o e hp hr hs h hxe hx.2.2, hdet] at heq
    simpa using heq
  · right
    intro x hx
    let c := b.transHomeomorph conjCLE.toHomeomorph
    have hxb : x ∈ b.source := hx
    have hxe : x ∈ e.source := hxb.1
    have hd : HasFDerivAt (c ∘ e.symm) (conjCLE : ℂ →L[ℝ] ℂ) (e x) := by
      refine (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [e.open_target.mem_nhds (e.map_source hxe)] with z hz
      exact congrArg conjCLE (e.right_inv hz)
    have hdet : (conjCLE : ℂ →L[ℝ] ℂ).det = -1 := by
      change LinearMap.det conjAe.toLinearEquiv.toLinearMap = -1
      rw [← LinearMap.det_toMatrix basisOneI, toMatrix_conjAe]
      norm_num [Matrix.det_fin_two]
    have heq := e.coe_localOrientationOfOrientedChart_eq_sign_det_smul basisOneI.orientation
      finrank_real_complex c hxe hx hd (by simp [hdet])
    apply Subtype.ext
    rw [orient_in_closedBall (-o) e hp hr hs h hxe hxb.2.2, hdet] at heq
    simpa using heq


end LowDimensionalTopology.Geometry.Teichmuller.Measured
