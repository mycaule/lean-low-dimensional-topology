/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.ActualClockPolygonCorner

/-! The original corner-trace predicate is invariant under reversing the
actual original path, with its literal endpoint interval reversed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC LowDimensionalTopology.Unproved.Teichmuller

/-- Actual closed traces of the reversed original path. -/
theorem actual_symm_extend_trace
    {a b : UpperHalfPlane} (γ : Path a b) (s t : ℝ) :
    (fun u : ℝ => (γ.symm.extend u : ℂ)) '' Icc s t =
      (fun u : ℝ => (γ.extend u : ℂ)) '' Icc (1 - t) (1 - s) := by
  apply Set.Subset.antisymm
  · rintro z ⟨u, hu, he⟩
    refine ⟨1 - u, ⟨by linarith only [hu.2], by linarith only [hu.1]⟩, ?_⟩
    change (γ.symm.extend u : ℂ) = z at he
    rwa [Path.extend_symm_apply] at he
  · rintro z ⟨u, hu, he⟩
    refine ⟨1 - u, ⟨by linarith only [hu.2], by linarith only [hu.1]⟩, ?_⟩
    change (γ.symm.extend (1 - u) : ℂ) = z
    rwa [Path.extend_symm_apply, sub_sub_cancel]

/-- The unchanged original corner-trace definition allows either traversal
orientation, so exact path reversal retains it. -/
theorem followsActualPolygonCorner_of_symm
    {a b : UpperHalfPlane} (γ : Path a b)
    {φ : ℂ → ℂ} {n : ℕ} [NeZero n] (P : PhiPolygon φ n) (j : Fin n)
    {l v : ℝ} {c : ℂ} {r : ℝ}
    (h : FollowsActualPolygonCorner γ.symm l v c r P j) :
    FollowsActualPolygonCorner γ (1 - v) (1 - l) c r P j := by
  obtain ⟨s, u, t, ε, η, hs, hls, hsu, hut, htv, ht, hε, hε1, hη, hη1, hfu, htr⟩ := h
  refine ⟨1 - t, 1 - u, 1 - s, ε, η, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith,
    hε, hε1, hη, hη1, ?_, ?_⟩
  · change (γ.symm.extend u : ℂ) = _ at hfu
    rwa [Path.extend_symm_apply] at hfu
  · have hleft := actual_symm_extend_trace γ u t
    have hright := actual_symm_extend_trace γ s u
    rcases htr with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · exact Or.inr ⟨hleft.symm.trans hR, hright.symm.trans hL⟩
    · exact Or.inl ⟨hleft.symm.trans hR, hright.symm.trans hL⟩

end LowDimensionalTopology.Geometry.Teichmuller
