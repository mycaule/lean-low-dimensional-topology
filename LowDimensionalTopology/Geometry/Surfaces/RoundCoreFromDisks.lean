/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.RoundCoreDoubleAtlas
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.Closed

/-! Disjoint actual complex disks produce the round collars needed for the compact double. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
namespace LowDimensionalTopology.Geometry.Surfaces

/-- Actual analytic disk charts with disjoint full targets and a fixed radius margin. -/
structure RoundDiskFamily {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) (b : ℕ) where
  chart : Fin b → OpenPartialHomeomorph ℂ X
  source : ∀ i, (chart i).source = ball (0 : ℂ) 2
  disjoint : Pairwise (fun i j => Disjoint (chart i).target (chart j).target)
  analytic : ∀ i, ∀ c ∈ R.charts,
    AnalyticOnNhd ℂ ((chart i).trans c) ((chart i).trans c).source

namespace RoundDiskFamily
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {b : ℕ}
  (D : RoundDiskFamily R b)

/-- The compact complement of the genuine open unit disks. -/
def core : Set X := (⋃ i, D.chart i '' ball (0 : ℂ) 1)ᶜ

theorem closedBall_subset_source (i : Fin b) : closedBall (0 : ℂ) 1 ⊆ (D.chart i).source := by
  rw [D.source]
  intro z hz
  exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt (by norm_num))

theorem open_disk (i : Fin b) : IsOpen (D.chart i '' ball (0 : ℂ) 1) :=
  (D.chart i).isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans (D.closedBall_subset_source i))

theorem isClosed_core : IsClosed D.core :=
  (isOpen_iUnion D.open_disk).isClosed_compl

theorem isCompact_core : IsCompact D.core := by
  let := R.compactSpace
  exact D.isClosed_core.isCompact

theorem mem_core_iff {x : X} : x ∈ D.core ↔ ∀ i, x ∉ D.chart i '' ball (0 : ℂ) 1 := by
  simp only [core, mem_compl_iff, mem_iUnion, not_exists]

theorem side (i : Fin b) {z : ℂ} (hz : z ∈ (D.chart i).source) :
    D.chart i z ∈ D.core ↔ 1 ≤ ‖z‖ := by
  rw [D.mem_core_iff]
  constructor
  · intro h
    by_contra hn
    exact h i ⟨z, mem_ball_zero_iff.mpr (not_le.mp hn), rfl⟩
  · intro hn j h
    obtain ⟨w, hw, he⟩ := h
    have hs := D.closedBall_subset_source j (ball_subset_closedBall hw)
    by_cases hji : j = i
    · subst j
      have hew := (D.chart i).injOn hs hz he
      exact (mem_ball_zero_iff.mp hw).not_ge (hew ▸ hn)
    · exact disjoint_left.mp (D.disjoint hji)
        ((D.chart j).map_source hs) (he.symm ▸ (D.chart i).map_source hz)

theorem closure_open_disk (i : Fin b) :
    closure (D.chart i '' ball (0 : ℂ) 1) = D.chart i '' closedBall (0 : ℂ) 1 := by
  let := R.t2Space
  have hclosure : closure (ball (0 : ℂ) 1) = closedBall (0 : ℂ) 1 :=
    closure_ball (0 : ℂ) (by norm_num)
  have hcompact : IsCompact (closure (ball (0 : ℂ) 1)) := by
    rw [hclosure]
    exact isCompact_closedBall _ _
  have hc : ContinuousOn (D.chart i) (closure (ball (0 : ℂ) 1)) := by
    rw [hclosure]
    exact (D.chart i).continuousOn.mono (D.closedBall_subset_source i)
  rw [← hclosure]
  exact (image_closure_of_isCompact hcompact hc).symm

theorem frontier_core : frontier D.core = ⋃ i, D.chart i '' sphere (0 : ℂ) 1 := by
  rw [core, frontier_compl, (isOpen_iUnion D.open_disk).frontier_eq,
    closure_iUnion_of_finite (fun i : Fin b => D.chart i '' ball (0 : ℂ) 1)]
  ext x
  simp only [Set.mem_sdiff, mem_iUnion]
  constructor
  · rintro ⟨⟨i, hi⟩, hx⟩
    rw [D.closure_open_disk] at hi
    obtain ⟨z, hz, rfl⟩ := hi
    have hn : ¬ ‖z‖ < 1 := fun h => hx ⟨i, z, mem_ball_zero_iff.mpr h, rfl⟩
    exact ⟨i, z, mem_sphere_zero_iff_norm.mpr
      (le_antisymm (mem_closedBall_zero_iff.mp hz) (not_lt.mp hn)), rfl⟩
  · rintro ⟨i, z, hz, rfl⟩
    have hs := D.closedBall_subset_source i (sphere_subset_closedBall hz)
    refine ⟨⟨i, ?_⟩, ?_⟩
    · rw [D.closure_open_disk]
      exact ⟨z, sphere_subset_closedBall hz, rfl⟩
    · rintro ⟨j, w, hw, he⟩
      have ht := D.closedBall_subset_source j (ball_subset_closedBall hw)
      by_cases hji : j = i
      · subst j
        have hew := (D.chart i).injOn ht hs he
        have hn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
        exact (mem_ball_zero_iff.mp hw).ne (hew.symm ▸ hn)
      · exact disjoint_left.mp (D.disjoint hji)
          ((D.chart j).map_source ht) (he.symm ▸ (D.chart i).map_source hs)

/-- The collars are the same literal disk coordinates, pointing out of the removed disks. -/
def collars : RoundCoreCollars D.core where
  compact := D.isCompact_core
  count := b
  e := D.chart
  disjoint := D.disjoint
  r _ := 3 / 2
  one_lt _ := by norm_num
  band := by
    intro i z _ hr
    rw [D.source]
    exact mem_ball_zero_iff.mpr (hr.trans_lt (by norm_num))
  side := fun i z hz => D.side i hz
  boundary := D.frontier_core

theorem collars_analytic : D.collars.AnalyticCollars R.toRiemannAtlas := D.analytic

/-- A genuine collar has retained interior points strictly beyond its unit circle. -/
theorem interior_core_nonempty (hb : 0 < b) : (interior D.core).Nonempty := by
  let i : Fin b := ⟨0, hb⟩
  let z : ℂ := 3 / 2
  have hnorm : ‖z‖ = 3 / 2 := by norm_num [z]
  have hz : z ∈ (D.chart i).source := by rw [D.source]; simpa [hnorm] using (by norm_num : (3 / 2 : ℝ) < 2)
  have hx : D.chart i z ∈ D.core := (D.side i hz).mpr (by rw [hnorm]; norm_num)
  refine ⟨D.chart i z, ?_⟩
  by_contra hn
  have hf : D.chart i z ∈ frontier D.core := ⟨subset_closure hx, hn⟩
  rw [D.frontier_core] at hf
  obtain ⟨j, w, hw, he⟩ := mem_iUnion.mp hf
  have hs := D.closedBall_subset_source j (sphere_subset_closedBall hw)
  have hji : j = i := by
    by_contra hij
    exact disjoint_left.mp (D.disjoint hij) ((D.chart j).map_source hs)
      (he.symm ▸ (D.chart i).map_source hz)
  subst j
  have hew := (D.chart i).injOn hs hz he
  have heq : ‖z‖ = 1 := by rw [← hew]; exact mem_sphere_zero_iff_norm.mp hw
  linarith

end RoundDiskFamily
end LowDimensionalTopology.Geometry.Surfaces
