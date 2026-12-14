/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.ActualClockPolygonCornerWithin

/-! Original polygon-corner traces on either half of a literal
concatenation pull back to that original arc's unchanged parameter. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC LowDimensionalTopology.Unproved.Teichmuller

 theorem trans_left_actual_extend_trace
    {a b c : UpperHalfPlane} (A : Path a b) (B : Path b c) (s t : ℝ) (ht : t ≤ 1 / 2) :
    (fun u : ℝ => ((A.trans B).extend u : ℂ)) '' Icc s t =
      (fun u : ℝ => (A.extend u : ℂ)) '' Icc (2 * s) (2 * t) := by
  apply Set.Subset.antisymm
  · rintro z ⟨u, hu, he⟩
    refine ⟨2 * u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
    change ((A.trans B).extend u : ℂ) = z at he
    rwa [Path.extend_trans_of_le_half A B (hu.2.trans ht)] at he
  · rintro z ⟨u, hu, he⟩
    refine ⟨u / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
    change ((A.trans B).extend (u / 2) : ℂ) = z
    rw [Path.extend_trans_of_le_half A B (by linarith [hu.2]),
      show 2 * (u / 2) = u by ring]
    exact he

 theorem trans_right_actual_extend_trace
    {a b c : UpperHalfPlane} (A : Path a b) (B : Path b c) (s t : ℝ) (hs : 1 / 2 ≤ s) :
    (fun u : ℝ => ((A.trans B).extend u : ℂ)) '' Icc s t =
      (fun u : ℝ => (B.extend u : ℂ)) '' Icc (2 * s - 1) (2 * t - 1) := by
  apply Set.Subset.antisymm
  · rintro z ⟨u, hu, he⟩
    refine ⟨2 * u - 1, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
    change ((A.trans B).extend u : ℂ) = z at he
    rwa [Path.extend_trans_of_half_le A B (hs.trans hu.1)] at he
  · rintro z ⟨u, hu, he⟩
    refine ⟨(u + 1) / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
    change ((A.trans B).extend ((u + 1) / 2) : ℂ) = z
    rw [Path.extend_trans_of_half_le A B (by linarith [hu.1]),
      show 2 * ((u + 1) / 2) - 1 = u by ring]
    exact he

/-- The original left arc follows every actual corner traced wholly in
the first half of its literal concatenation. -/
theorem followsActualPolygonCorner_of_trans_left
    {a b c : UpperHalfPlane} (A : Path a b) (B : Path b c)
    {φ : ℂ → ℂ} {n : ℕ} [NeZero n] (P : PhiPolygon φ n) (j : Fin n)
    {a₀ : ℂ} {r : ℝ} (h : FollowsActualPolygonCorner (A.trans B) 0 (1 / 2) a₀ r P j) :
    FollowsActualPolygonCorner A 0 1 a₀ r P j := by
  obtain ⟨s, u, t, ε, η, hs, _, hsu, hut, htv, _, hε, hε1, hη, hη1, hfu, htr⟩ := h
  refine ⟨2 * s, 2 * u, 2 * t, ε, η, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, hε, hε1, hη, hη1, ?_, ?_⟩
  · change ((A.trans B).extend u : ℂ) = _ at hfu
    rwa [Path.extend_trans_of_le_half A B (by linarith)] at hfu
  · have hL := trans_left_actual_extend_trace A B s u (by linarith)
    have hR := trans_left_actual_extend_trace A B u t htv
    rcases htr with ⟨hL', hR'⟩ | ⟨hL', hR'⟩
    · exact Or.inl ⟨hL.symm.trans hL', hR.symm.trans hR'⟩
    · exact Or.inr ⟨hL.symm.trans hL', hR.symm.trans hR'⟩

/-- The original right arc follows every actual corner traced wholly in
the second half of its literal concatenation. -/
theorem followsActualPolygonCorner_of_trans_right
    {a b c : UpperHalfPlane} (A : Path a b) (B : Path b c)
    {φ : ℂ → ℂ} {n : ℕ} [NeZero n] (P : PhiPolygon φ n) (j : Fin n)
    {a₀ : ℂ} {r : ℝ} (h : FollowsActualPolygonCorner (A.trans B) (1 / 2) 1 a₀ r P j) :
    FollowsActualPolygonCorner B 0 1 a₀ r P j := by
  obtain ⟨s, u, t, ε, η, _, hs, hsu, hut, htv, _, hε, hε1, hη, hη1, hfu, htr⟩ := h
  refine ⟨2 * s - 1, 2 * u - 1, 2 * t - 1, ε, η, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, hε, hε1, hη, hη1, ?_, ?_⟩
  · change ((A.trans B).extend u : ℂ) = _ at hfu
    rwa [Path.extend_trans_of_half_le A B (by linarith)] at hfu
  · have hL := trans_right_actual_extend_trace A B s u hs
    have hR := trans_right_actual_extend_trace A B u t (by linarith)
    rcases htr with ⟨hL', hR'⟩ | ⟨hL', hR'⟩
    · exact Or.inl ⟨hL.symm.trans hL', hR.symm.trans hR'⟩
    · exact Or.inr ⟨hL.symm.trans hL', hR.symm.trans hR'⟩

end LowDimensionalTopology.Geometry.Teichmuller
