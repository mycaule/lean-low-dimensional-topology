/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.Developing.AnalyticFrames
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticIdentity
public import Mathlib.Topology.LocallyConstant.Basic
public import LowDimensionalTopology.External.TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-! Genuine positive real Mobius germs on a connected region have one
single global action. The matrix at a specified anchor is retained; only
its actual action, rather than a nonunique sign representative, is continued. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Surfaces

private def realSLAnalyticIsometry (A : SL(2, ℝ)) : halfPlaneAnalyticIsometryGroup :=
  positiveRealGLAnalyticIsometry (Matrix.SpecialLinearGroup.toGL A) (by simp)

private theorem realSLAnalyticIsometry_apply (A : SL(2, ℝ)) (z : ℍ) :
    (realSLAnalyticIsometry A).val z = A • z := by
  change Matrix.SpecialLinearGroup.toGL A • z = A • z
  exact Matrix.SpecialLinearGroup.toGL_smul A z

private theorem analyticIsometry_eq_of_germ
    (G K : halfPlaneAnalyticIsometryGroup) {x : ℍ}
    (h : (G.val : ℍ → ℍ) =ᶠ[𝓝 x] (K.val : ℍ → ℍ)) : G = K := by
  have heq := G.property.2.eq_of_eventuallyEq K.property.2 h
  exact Subtype.ext (Homeomorph.ext (congrFun heq))

/-- Positive real Mobius germs continue to the same actual matrix action
on every preconnected region, preserving any supplied anchor matrix. -/
theorem realSL_eqOn_of_germs {U : Set ℍ} (hU : IsPreconnected U)
    (F : ℍ → ℍ)
    (hF : ∀ x ∈ U, ∃ A : SL(2, ℝ), (fun z : ℍ => A • z) =ᶠ[𝓝 x] F)
    {x : ℍ} (hx : x ∈ U) (A : SL(2, ℝ))
    (hA : (fun z : ℍ => A • z) =ᶠ[𝓝 x] F) :
    EqOn (fun z : ℍ => A • z) F U := by
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU
  let G : U → halfPlaneAnalyticIsometryGroup := fun y =>
    realSLAnalyticIsometry (hF y.val y.property).choose
  have hG (y : U) : (G y).val =ᶠ[𝓝 y.val] F := by
    filter_upwards [(hF y.val y.property).choose_spec] with z hz
    exact (realSLAnalyticIsometry_apply _ z).trans hz
  have hlocal : IsLocallyConstant G := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    have hopen : IsOpen {z : ℍ | ((G y).val : ℍ → ℍ) =ᶠ[𝓝 z] F} :=
      isOpen_setOfPred_eventually_nhds
    have hnear := continuous_subtype_val.continuousAt.eventually (hopen.mem_nhds (hG y))
    filter_upwards [hnear] with z hz
    exact analyticIsometry_eq_of_germ _ _ ((hG z).trans hz.symm)
  have hAx : realSLAnalyticIsometry A = G ⟨x, hx⟩ := by
    apply analyticIsometry_eq_of_germ
    have hA' : ((realSLAnalyticIsometry A).val : ℍ → ℍ) =ᶠ[𝓝 x] F := by
      filter_upwards [hA] with z hz
      exact (realSLAnalyticIsometry_apply _ z).trans hz
    exact hA'.trans (hG ⟨x, hx⟩).symm
  intro y hy
  have heq : realSLAnalyticIsometry A = G ⟨y, hy⟩ :=
    hAx.trans (hlocal.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩)
  calc
    A • y = (realSLAnalyticIsometry A).val y := (realSLAnalyticIsometry_apply A y).symm
    _ = (G ⟨y, hy⟩).val y := by rw [heq]
    _ = F y := (hG ⟨y, hy⟩).eq_of_nhds

/-- A nonempty connected region of actual positive Mobius germs is the
restriction of one determinant-one real matrix, with the original map unchanged. -/
theorem exists_realSL_eqOn_of_germs {U : Set ℍ} (hU : IsPreconnected U)
    (hne : U.Nonempty) (F : ℍ → ℍ)
    (hF : ∀ x ∈ U, ∃ A : SL(2, ℝ), (fun z : ℍ => A • z) =ᶠ[𝓝 x] F) :
    ∃ A : SL(2, ℝ), EqOn (fun z : ℍ => A • z) F U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨A, hA⟩ := hF x hx
  exact ⟨A, realSL_eqOn_of_germs hU F hF hx A hA⟩

/-- The continued action preserves every actual pairwise distance in the
region; no path or clock is reparametrized. -/
theorem dist_eq_of_realSL_germs {U : Set ℍ} (hU : IsPreconnected U)
    (F : ℍ → ℍ)
    (hF : ∀ x ∈ U, ∃ A : SL(2, ℝ), (fun z : ℍ => A • z) =ᶠ[𝓝 x] F)
    {x y : ℍ} (hx : x ∈ U) (hy : y ∈ U) :
    dist (F x) (F y) = dist x y := by
  obtain ⟨A, hA⟩ := exists_realSL_eqOn_of_germs hU ⟨x, hx⟩ F hF
  rw [← hA hx, ← hA hy]
  change dist (A • x) (A • y) = dist x y
  rw [← realSLAnalyticIsometry_apply A x, ← realSLAnalyticIsometry_apply A y]
  exact (realSLAnalyticIsometry A).property.1.dist_eq x y

end LowDimensionalTopology.Geometry.Hyperbolic
