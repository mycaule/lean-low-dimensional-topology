/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeHyperbolicAtlasCoverGerms
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.RealSLGermCancellation
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Displacement.DisplacementFunctions

/-! An actual continuous lift of a map expressed by the given raw
hyperbolic charts is one real determinant-one action on a connected
canonical region. Its native target cover is the original specified one.
Continuity extends the resulting square to the real frontier cuffs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Teichmuller.LocalPoincareAtlas
open Surfaces Hyperbolic
universe u v
variable {X : Type u} [TopologicalSpace X]
variable (R : ClosedRiemannSurface X) {ι : Type v}
variable (T : ι → OpenPartialHomeomorph X ℍ)
variable (hcover : ∀ x : X, ∃ i, x ∈ (T i).source)
variable (ha : ∀ i (e : OriginalComplexChart R.toRiemannSurface),
  AnalyticOnNhd ℂ (fun z => (T i (e.val.symm z) : ℂ)) (e.val.symm.trans (T i)).source)
variable (hSL : ∀ i j x, x ∈ (T i).source → x ∈ (T j).source →
  ∃ A : SL(2, ℝ), (T j : X → ℍ) =ᶠ[𝓝 x] fun y => A • T i y)

include hcover ha hSL in
/-- The actual native target metric supplies every target chart germ;
the actual source chart squares therefore determine the same whole lift. -/
theorem exists_realSL_eqOn_of_native_cover_lift
    (N : HyperbolicSurfaceModel R.toRiemannSurface) (f : ℍ → X)
    {U : Set ℍ} (hU : IsOpen U) (hcon : IsPreconnected U) (hne : U.Nonempty)
    (G : ℍ → ℍ) (hG : ContinuousOn G U)
    (hcov : ∀ z ∈ U, N.halfPlaneCover (G z) = f z)
    (hsource : ∀ x ∈ U, ∃ i, f x ∈ (T i).source ∧
      ∃ B : SL(2, ℝ), (fun z => T i (f z)) =ᶠ[𝓝 x] fun z : ℍ => B • z) :
    ∃ A : SL(2, ℝ), EqOn (fun z : ℍ => A • z) G U ∧
      ∀ z ∈ U, N.halfPlaneCover (A • z) = f z := by
  obtain ⟨A, hA⟩ := exists_realSL_eqOn_of_cover_chart_germs
    N.halfPlaneCover T f hU hcon hne G hG hcov
    (fun i w hw => native_halfPlane_cover_realSL_germ R T hcover ha hSL N i w hw) hsource
  refine ⟨A, hA, ?_⟩
  intro z hz
  have heq : A • z = G z := hA hz
  rw [heq]
  exact hcov z hz

include hcover ha hSL in
/-- The same native covering square extends to the whole closure, so
frontier cuffs use the same matrix even though they are outside the open
pants kernel. Only the given actual map needs to be continuous there. -/
theorem exists_realSL_closure_cover_square_of_native_cover_lift
    (N : HyperbolicSurfaceModel R.toRiemannSurface) (f : ℍ → X)
    {U : Set ℍ} (hU : IsOpen U) (hcon : IsPreconnected U) (hne : U.Nonempty)
    (hf : ContinuousOn f (closure U)) (G : ℍ → ℍ) (hG : ContinuousOn G U)
    (hcov : ∀ z ∈ U, N.halfPlaneCover (G z) = f z)
    (hsource : ∀ x ∈ U, ∃ i, f x ∈ (T i).source ∧
      ∃ B : SL(2, ℝ), (fun z => T i (f z)) =ᶠ[𝓝 x] fun z : ℍ => B • z) :
    ∃ A : SL(2, ℝ), EqOn (fun z : ℍ => A • z) G U ∧
      ∀ z ∈ closure U, N.halfPlaneCover (A • z) = f z := by
  let := R.t2Space
  obtain ⟨A, hA, hp⟩ :=
    exists_realSL_eqOn_of_native_cover_lift R T hcover ha hSL N f hU hcon hne G hG hcov hsource
  refine ⟨A, hA, ?_⟩
  have hcont : Continuous (fun z : ℍ => N.halfPlaneCover (A • z)) :=
    N.halfPlaneCover_covering.continuous.comp (hSLIsometry A).continuous
  exact (show EqOn (fun z : ℍ => N.halfPlaneCover (A • z)) f U from hp).of_subset_closure
    hcont.continuousOn hf subset_closure Subset.rfl

end LowDimensionalTopology.Geometry.Teichmuller.LocalPoincareAtlas
