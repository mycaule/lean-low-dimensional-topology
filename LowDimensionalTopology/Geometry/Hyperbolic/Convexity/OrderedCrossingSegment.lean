/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.HalfPlanes

/-! An intermediate line crossed by an actual source geodesic separates
the two disjoint endpoint lines. After an arbitrary ambient homeomorphism,
every actual joining hyperbolic segment still meets the intermediate image.
The intersection is proved from connectedness, rather than supplied. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic

private theorem closedHSegment_left_mem (z w : ℍ) : z ∈ closedHSegment z w := by
  by_cases hzw : z = w
  · simp only [hzw, closedHSegment_self, mem_singleton_iff]
  · exact mem_closedHSegment_of_dist_triangle_eq hzw (by simp only [dist_self, zero_add])

private theorem closedHSegment_right_mem (z w : ℍ) : w ∈ closedHSegment z w := by
  by_cases hzw : z = w
  · simp only [hzw, closedHSegment_self, mem_singleton_iff]
  · exact mem_closedHSegment_of_dist_triangle_eq hzw (by simp only [dist_self, add_zero])

/-- Every actual closed hyperbolic segment is preconnected. -/
theorem isPreconnected_closedHSegment (z w : ℍ) : IsPreconnected (closedHSegment z w) := by
  by_cases hzw : z = w
  · simp only [hzw, closedHSegment_self]
    exact isPreconnected_singleton
  obtain ⟨δ, hδ, s, t, hst, hs, ht, _⟩ := closedHSegment_left_mem z w
  have hst' : s < t := lt_of_le_of_ne hst (fun he =>
    hzw (hs.symm.trans ((congrArg δ he).trans ht)))
  rw [← hs, ← ht, closedHSegment_eq_image_Icc hδ hst']
  exact isPreconnected_Icc.image δ hδ.1.continuous.continuousOn

/-- An original middle crossing forces a genuine intersection with every
target joining segment, even when the target homeomorphism is not an isometry. -/
theorem exists_moving_crossing_point_on_closedHSegment
    {γ α β κ : ℝ → ℍ} (hγ : IsHGeodesicParam γ)
    (hα : Continuous α) (hβ : Continuous β) (hκ : IsHGeodesicParam κ)
    (hακ : Disjoint (range α) (range κ)) (hβκ : Disjoint (range β) (range κ))
    {x c y : ℝ} (hxc : x < c) (hcy : c < y)
    (hx : γ x ∈ range α) (hc : γ c ∈ range κ) (hy : γ y ∈ range β)
    (F : ℍ ≃ₜ ℍ) (u v : ℝ) :
    ∃ w : ℝ, F (κ w) ∈ closedHSegment (F (α u)) (F (β v)) := by
  obtain ⟨L, hL⟩ := exists_halfPlaneLine_of_isHLine hκ.2
  have hxL : γ x ∉ L.carrier := by
    rw [hL]
    exact fun h => Set.disjoint_left.mp hακ hx h
  have hyL : γ y ∉ L.carrier := by
    rw [hL]
    exact fun h => Set.disjoint_left.mp hβκ hy h
  have hnot : γ y ∉ openHHalfPlane L (γ x) := by
    intro hyC
    have hcseg : γ c ∈ closedHSegment (γ x) (γ y) := by
      rw [closedHSegment_eq_image_Icc hγ (hxc.trans hcy)]
      exact ⟨c, ⟨hxc.le, hcy.le⟩, rfl⟩
    have hcC := openHHalfPlane_hConvex L (γ x) hxL (γ x)
      (mem_connectedComponentIn hxL) (γ y) hyC hcseg
    exact connectedComponentIn_subset L.carrierᶜ (γ x) hcC (hL ▸ hc)
  by_contra hno
  push Not at hno
  let Q := F.symm '' closedHSegment (F (α u)) (F (β v))
  have hQ : IsPreconnected Q :=
    (isPreconnected_closedHSegment _ _).image F.symm F.symm.continuous.continuousOn
  have hαuQ : α u ∈ Q := by
    exact ⟨F (α u), closedHSegment_left_mem _ _, F.symm_apply_apply _⟩
  have hβvQ : β v ∈ Q := by
    exact ⟨F (β v), closedHSegment_right_mem _ _, F.symm_apply_apply _⟩
  have hQsub : Q ⊆ L.carrierᶜ := by
    rintro z ⟨p, hp, rfl⟩ hz
    have hzκ : F.symm p ∈ range κ := hL ▸ hz
    obtain ⟨w, hw⟩ := hzκ
    apply hno w
    have hh : F (κ w) = p := (congrArg F hw).trans (F.apply_symm_apply p)
    exact hh.symm ▸ hp
  have hpre₁ : IsPreconnected (range α ∪ Q) :=
    IsPreconnected.union (α u) (mem_range_self u) hαuQ (isPreconnected_range hα) hQ
  have hpre : IsPreconnected ((range α ∪ Q) ∪ range β) :=
    IsPreconnected.union (β v) (Or.inr hβvQ) (mem_range_self v) hpre₁ (isPreconnected_range hβ)
  have hsub : (range α ∪ Q) ∪ range β ⊆ L.carrierᶜ := by
    intro z hz
    rcases hz with (hz | hz) | hz
    · rw [hL]
      exact fun hh => Set.disjoint_left.mp hακ hz hh
    · exact hQsub hz
    · rw [hL]
      exact fun hh => Set.disjoint_left.mp hβκ hz hh
  have hyC := hpre.subset_connectedComponentIn (Or.inl (Or.inl hx)) hsub (Or.inr hy)
  exact hnot hyC

/-- The same constructed intermediate point splits the actual target
distance into the sum of the two actual subsegment distances. -/
theorem exists_moving_crossing_point_distance_add
    {γ α β κ : ℝ → ℍ} (hγ : IsHGeodesicParam γ)
    (hα : Continuous α) (hβ : Continuous β) (hκ : IsHGeodesicParam κ)
    (hακ : Disjoint (range α) (range κ)) (hβκ : Disjoint (range β) (range κ))
    {x c y : ℝ} (hxc : x < c) (hcy : c < y)
    (hx : γ x ∈ range α) (hc : γ c ∈ range κ) (hy : γ y ∈ range β)
    (F : ℍ ≃ₜ ℍ) (u v : ℝ) :
    ∃ w : ℝ, dist (F (α u)) (F (κ w)) + dist (F (κ w)) (F (β v)) =
      dist (F (α u)) (F (β v)) := by
  obtain ⟨w, hw⟩ := exists_moving_crossing_point_on_closedHSegment hγ hα hβ hκ
    hακ hβκ hxc hcy hx hc hy F u v
  exact ⟨w, dist_triangle_eq_of_mem_closedHSegment hw⟩

end LowDimensionalTopology.Geometry.Hyperbolic
