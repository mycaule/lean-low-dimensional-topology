/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.RoundCoreAnalyticSurface

public import LowDimensionalTopology.Geometry.Surfaces.Topology.FiniteSmoothDiskNeighborhoods

/-! The analytic disks have precisely the required closed images, keeping all the original boundary points. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Surfaces


open scoped Manifold ContDiff
open IsManifold

namespace RoundCoreCollars
variable {X : Type} [TopologicalSpace X] {K : Set X} (D : RoundCoreCollars K)

/-- Every crossing chart gives a real smooth disk neighborhood in the
actual complex structure of the closed surface. -/
theorem exists_disks (T : ClosedRiemannSurface D.Space)
    (b : Fin D.count → OpenPartialHomeomorph ℂ D.Space)
    (hb : ∀ i, (b i).source = Metric.ball (0 : ℂ) (D.r i))
    (he : ∀ i, EqOn (b i) (D.patch i) (b i).source)
    (hm : ∀ i, (b i).symm ∈ T.charts) :
    ∃ d : Fin D.count → SmoothDiskNeighborhood T.toRiemannSurface,
      ∀ i (w : Disk), (d i).chart w.val = D.caps (i, w) := by
  let := T.toRiemannAtlas.toChartedSpace
  let := T.toRiemannAtlas.isRealSmoothManifold
  have hs (i) : Metric.closedBall (0 : ℂ) 1 ⊆ (b i).source := by
    rw [hb]
    exact Metric.closedBall_subset_ball (D.one_lt i)
  have ha (i) : (b i).symm ∈ maximalAtlas 𝓘(ℝ, ℂ) ∞ D.Space :=
    subset_maximalAtlas (hm i)
  let d : Fin D.count → SmoothDiskNeighborhood T.toRiemannSurface := fun i =>
    { chart := b i
      closedBall_subset_source := hs i
      contMDiffOn_forward := contMDiffOn_symm_of_mem_maximalAtlas (ha i)
      contMDiffOn_inverse := contMDiffOn_of_mem_maximalAtlas (ha i) }
  exact ⟨d, fun i w => (he i (hs i w.property)).trans (D.patch_inner i w)⟩

variable {T : ClosedRiemannSurface D.Space}
  (d : Fin D.count → SmoothDiskNeighborhood T.toRiemannSurface)
  (hd : ∀ i (w : Disk), (d i).chart w.val = D.caps (i, w))

include hd

theorem closedDisk_eq_caps (i : Fin D.count) :
    (d i).closedDisk = range (fun z : Disk => D.caps (i, z)) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, (hd i _).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z.val, z.property, hd i z⟩

theorem closedDisks_disjoint : Pairwise (fun i j => Disjoint (d i).closedDisk (d j).closedDisk) := by
  intro i j hij
  rw [D.closedDisk_eq_caps d hd, D.closedDisk_eq_caps d hd]
  apply disjoint_left.mpr
  rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
  exact hij (congrArg Prod.fst (D.caps_injective hw.symm))

theorem mem_closedDisks_iff (y : D.Space) :
    y ∈ ⋃ i, (d i).closedDisk ↔ y ∈ range D.caps := by
  simp_rw [D.closedDisk_eq_caps d hd]
  constructor
  · intro hy
    obtain ⟨i, w, rfl⟩ := mem_iUnion.mp hy
    exact ⟨(i, w), rfl⟩
  · rintro ⟨⟨i, w⟩, rfl⟩
    exact mem_iUnion.mpr ⟨i, w, rfl⟩

theorem core_not_mem_openDisk (x : K) (i : Fin D.count) : D.core x ∉ (d i).openDisk := by
  rintro ⟨z, hz, he⟩
  let w : Disk := ⟨z, Metric.ball_subset_closedBall hz⟩
  obtain ⟨a, _, h⟩ := (D.core_eq_caps_iff x (i, w)).mp (he.symm.trans (hd i w))
  have heq : (a.2 : ℂ) = z := congrArg (fun p : Fin D.count × Disk => p.2.val) h
  have hlt : ‖z‖ < 1 := by simpa using hz
  rw [← heq, Circle.norm_coe] at hlt
  exact lt_irrefl _ hlt

theorem mem_core_iff_outside_openDisks (y : D.Space) :
    y ∈ range D.core ↔ ∀ i, y ∉ (d i).openDisk := by
  constructor
  · rintro ⟨x, rfl⟩
    exact D.core_not_mem_openDisk d hd x
  · intro hy
    have h : y ∈ range D.core ∪ range D.caps := D.core_union_caps.symm ▸ mem_univ _
    rcases h with h | ⟨⟨i, z⟩, rfl⟩
    · exact h
    · have hz : ‖z.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using z.property
      rcases hz.eq_or_lt with he | hl
      · let u : Circle := ⟨z.val, show z.val ∈ Metric.sphere (0 : ℂ) 1 by simpa using he⟩
        exact ⟨_, D.core_seam (i, u)⟩
      · exact False.elim (hy i ⟨z.val, by simpa using hl, hd i z⟩)

end RoundCoreCollars


end LowDimensionalTopology.Geometry.Surfaces
