/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Fuchsian.Generation.CocompactOrbitSubsequence
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ThickClosedSurfaceDiameter
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleSystole
public import LowDimensionalTopology.Geometry.Surfaces.Covering.DeckTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalReflectionCorrectedMarking
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalMarkedLengthEmbeddings

/-! The actual half-plane deck actions and their marked orbits. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius Fuchsian
open Filter

namespace ThickMarking

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    (B : HyperbolicSurfaceModel R) (M : HyperbolicSurfaceModel S)

/-- Transport every deck transformation by one homeomorphism upstairs. -/
theorem exists_deck_transport (f : X ≃ₜ Y) :
    ∃ (L : ℍ ≃ₜ ℍ) (ρ : deck B.halfPlaneCover ≃* deck M.halfPlaneCover),
      (∀ z, M.halfPlaneCover (L z) = f (B.halfPlaneCover z)) ∧
      ∀ a z, L (a • z) = ρ a • L z := by
  let := R.t2Space
  let := S.t2Space
  let := R.connectedSpace
  let := S.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  obtain ⟨_, _, hp⟩ := B.exists_halfPlaneCover_uniformization
  obtain ⟨_, _, hq⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨τ, hτ⟩ := hq.2.2.1 (f (B.halfPlaneCover UpperHalfPlane.I))
  obtain ⟨L, hL, _⟩ := LiZhongQC.exists_lift hp hq f UpperHalfPlane.I τ hτ
  obtain ⟨ρ, hρ⟩ := exists_deck_transport_of_lift B.halfPlaneCover M.halfPlaneCover f L hL
  exact ⟨L, ρ, hL, fun a z => (hρ a z).symm⟩

/-- A genuine deck transformation is represented globally by one matrix.
We do not need choices of representatives compatible with multiplication. -/
theorem matrix_of_deck (a : deck M.halfPlaneCover) :
    ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ, ∀ z : ℍ, a • z = A • z := by
  let := S.toRiemannAtlas.toChartedSpace
  obtain ⟨_, _, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hA, ha⟩ := (hp.2.2.2 UpperHalfPlane.I (a • UpperHalfPlane.I)).mp
    (deck.proj_smul a _).symm
  have he : (fun z : ℍ => a • z) = fun z : ℍ => A • z :=
    M.halfPlaneCover_covering.eq_of_comp_eq a.val.continuous (hSLIsometry A).continuous
      (by funext z; exact (deck.proj_smul a z).trans (LiZhongQC.s30a_p_smul hp hA z).symm)
      _ ha.symm
  exact ⟨A, congrFun he⟩

/-- The actual orbit of the marked base point, indexed by a fixed source group. -/
def orbit {G : Type} [Group G] {D : ℝ} (ρ : G ≃* deck M.halfPlaneCover)
    (hD : ∀ z w, ∃ v, M.halfPlaneCover v = M.halfPlaneCover w ∧ dist z v ≤ D) :
    CocompactOrbit G D where
  point a := ρ a • UpperHalfPlane.I
  base := by rw [map_one, one_smul]
  injective := by
    intro a b hab
    apply ρ.injective
    exact (covering_existsUnique_deck_map M.halfPlaneCover_covering UpperHalfPlane.I
      (ρ b • UpperHalfPlane.I) (deck.proj_smul (ρ b) _).symm).unique hab rfl
  invariant a b c := by
    obtain ⟨A, hA⟩ := matrix_of_deck M (ρ a)
    rw [map_mul, map_mul, mul_smul, mul_smul, hA, hA]
    exact (hSLIsometry A).dist_eq _ _
  dense z := by
    obtain ⟨v, hv, hd⟩ := hD z UpperHalfPlane.I
    obtain ⟨a, ha⟩ := covering_exists_deck_map M.halfPlaneCover_covering _ _ hv.symm
    refine ⟨ρ.symm a, ?_⟩
    rwa [ρ.apply_symm_apply, ha]

end ThickMarking

end LowDimensionalTopology.Geometry.Teichmuller
