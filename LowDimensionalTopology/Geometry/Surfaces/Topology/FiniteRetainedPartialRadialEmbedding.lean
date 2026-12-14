/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.FiniteRetainedRadialDeformation

/-! Before its endpoint, the actual radial deformation remains injective. This
moves entire curve families away from punctures without collapsing any arc. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Topology unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
namespace SmoothDiskNeighborhood
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  (d : SmoothDiskNeighborhood R.toRiemannSurface)

private theorem partial_radial_norm (t : I) {z : ℂ} (hz : z ≠ 0) :
    ‖radialCoordinate t z‖ = (1 - (t : ℝ)) * ‖z‖ + (t : ℝ) := by
  have hn : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) / ‖z‖ :=
    add_nonneg (sub_nonneg.mpr t.property.2) (div_nonneg t.property.1 (norm_nonneg _))
  rw [radialCoordinate, norm_smul, Real.norm_of_nonneg hn, add_mul,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

/-- At a time strictly below one, the punctured radial coordinate is injective. -/
theorem radialCoordinate_injOn (t : I) (ht : (t : ℝ) < 1) :
    InjOn (radialCoordinate t) {z : ℂ | z ≠ 0} := by
  intro z hz w hw he
  have heq := congrArg norm he
  rw [partial_radial_norm t hz, partial_radial_norm t hw] at heq
  have hn : ‖z‖ = ‖w‖ := by nlinarith
  have hc : 0 < (1 - (t : ℝ)) + (t : ℝ) / ‖w‖ :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr ht) (div_nonneg t.property.1 (norm_nonneg _))
  rw [radialCoordinate, radialCoordinate, hn] at he
  exact (smul_right_injective ℂ hc.ne') he

private theorem partial_mem_target {x : X} (hx : x ∈ d.closedDisk) : x ∈ d.chart.target := by
  obtain ⟨z, hz, rfl⟩ := hx
  exact d.chart.map_source (d.closedBall_subset_source hz)

private theorem partial_inverse_ball {x : X} (hx : x ∈ d.closedDisk) :
    d.chart.symm x ∈ closedBall (0 : ℂ) 1 := by
  obtain ⟨z, hz, rfl⟩ := hx
  simpa only [d.chart.left_inv (d.closedBall_subset_source hz)] using hz

private theorem partial_coordinate_ball (t : I) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    radialCoordinate t z ∈ closedBall (0 : ℂ) 1 := by
  by_cases he : z = 0
  · simp [he, radialCoordinate]
  apply mem_closedBall_zero_iff.mpr
  rw [partial_radial_norm t he]
  have hn := mem_closedBall_zero_iff.mp hz
  have hm := mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hn)
  nlinarith

/-- The same actual surface map is injective away from the disk center. -/
theorem radialPush_injOn (t : I) (ht : (t : ℝ) < 1) :
    InjOn (d.radialPush t) {x : X | x ≠ d.center} := by
  intro x hx y hy he
  classical
  by_cases hxc : x ∈ d.closedDisk
  · by_cases hyc : y ∈ d.closedDisk
    · have hxn : d.chart.symm x ≠ 0 := by
        intro h
        exact hx ((d.chart.right_inv (d.partial_mem_target hxc)).symm.trans (congrArg d.chart h))
      have hyn : d.chart.symm y ≠ 0 := by
        intro h
        exact hy ((d.chart.right_inv (d.partial_mem_target hyc)).symm.trans (congrArg d.chart h))
      rw [radialPush, ite_eq_left hxc, radialPush, ite_eq_left hyc] at he
      have hh := d.chart.injOn
        (d.closedBall_subset_source (partial_coordinate_ball t (d.partial_inverse_ball hxc)))
        (d.closedBall_subset_source (partial_coordinate_ball t (d.partial_inverse_ball hyc))) he
      have hxy := radialCoordinate_injOn t ht hxn hyn hh
      exact (d.chart.right_inv (d.partial_mem_target hxc)).symm.trans
        ((congrArg d.chart hxy).trans (d.chart.right_inv (d.partial_mem_target hyc)))
    · have hfix : d.radialPush t y = y := by simp [radialPush, hyc]
      exact False.elim (hyc ((he.trans hfix) ▸ d.radialPush_mem_closedDisk t hxc))
  · by_cases hyc : y ∈ d.closedDisk
    · have hfix : d.radialPush t x = x := by simp [radialPush, hxc]
      exact False.elim (hxc ((he.symm.trans hfix) ▸ d.radialPush_mem_closedDisk t hyc))
    · simpa only [radialPush, ite_eq_right hxc, ite_eq_right hyc] using he

/-- At time t the punctured disk lies outside the open disk of radius t. -/
theorem radialPush_not_mem_radiusDisk (t : I) {x : X} (hx : x ≠ d.center) :
    d.radialPush t x ∉ d.chart '' ball (0 : ℂ) (t : ℝ) := by
  classical
  by_cases hc : x ∈ d.closedDisk
  · have hn : d.chart.symm x ≠ 0 := by
      intro h
      exact hx ((d.chart.right_inv (d.partial_mem_target hc)).symm.trans (congrArg d.chart h))
    rw [radialPush, ite_eq_left hc]
    rintro ⟨z, hz, he⟩
    have hs : z ∈ d.chart.source := d.closedBall_subset_source
      (mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hz).le.trans t.property.2))
    have hez := d.chart.injOn hs
      (d.closedBall_subset_source (partial_coordinate_ball t (d.partial_inverse_ball hc))) he
    have hnorm := partial_radial_norm t hn
    have hnon := mul_nonneg (sub_nonneg.mpr t.property.2) (norm_nonneg (d.chart.symm x))
    have hlt := mem_ball_zero_iff.mp hz
    rw [hez, hnorm] at hlt
    linarith
  · have hfix : d.radialPush t x = x := by simp [radialPush, hc]
    rw [hfix]
    rintro ⟨z, hz, rfl⟩
    exact hc ⟨z, mem_closedBall_zero_iff.mpr
      ((mem_ball_zero_iff.mp hz).le.trans t.property.2), rfl⟩

/-- Deforming another disjoint disk preserves the smaller deleted disk. -/
theorem radialPush_not_mem_disjoint_radiusDisk
    (e : SmoothDiskNeighborhood R.toRiemannSurface)
    (hde : Disjoint d.closedDisk e.closedDisk) (t : I) {x : X}
    (hx : x ∉ e.chart '' ball (0 : ℂ) (t : ℝ)) :
    d.radialPush t x ∉ e.chart '' ball (0 : ℂ) (t : ℝ) := by
  classical
  by_cases hc : x ∈ d.closedDisk
  · rintro ⟨z, hz, he⟩
    exact disjoint_left.mp hde (d.radialPush_mem_closedDisk t hc)
      ⟨z, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hz).le.trans t.property.2), he⟩
  · simpa only [radialPush, ite_eq_right hc] using hx

end SmoothDiskNeighborhood
namespace FiniteRetainedBoundaryData
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  (D : FiniteRetainedBoundaryData R)

theorem diskRadialPush_injective (i : Fin D.circleCount) (t : I) (ht : (t : ℝ) < 1) :
    Function.Injective (D.diskRadialPush i t) := by
  intro x y he
  exact Subtype.ext ((D.disks i).radialPush_injOn t ht (x.property.2 i) (y.property.2 i)
    (congrArg Subtype.val he))

theorem radialPushList_injective (l : List (Fin D.circleCount)) (t : I) (ht : (t : ℝ) < 1) :
    Function.Injective (D.radialPushList l t) := by
  induction l with
  | nil => exact Function.injective_id
  | cons i l ih => exact (D.diskRadialPush_injective i t ht).comp ih

/-- The genuine radial motion, stopped at one specified time. -/
def partialRadialMap (t : I) : C(D.CenterPunctured, D.CenterPunctured) where
  toFun x := D.radialDeformation (t, x)
  continuous_toFun := D.radialDeformation_continuous.comp (continuous_const.prodMk continuous_id)

theorem partialRadialMap_injective (t : I) (ht : (t : ℝ) < 1) :
    Function.Injective (D.partialRadialMap t) :=
  D.radialPushList_injective _ t ht

/-- The stopped map is homotopic to the identity on the same punctured surface. -/
def partialRadialHomotopy (t : I) :
    ContinuousMap.Homotopy (ContinuousMap.id D.CenterPunctured) (D.partialRadialMap t) where
  toFun p := D.radialDeformation (⟨(p.1 : ℝ) * (t : ℝ),
    mul_nonneg p.1.property.1 t.property.1,
    (mul_le_mul_of_nonneg_right p.1.property.2 t.property.1).trans (by simpa using t.property.2)⟩, p.2)
  continuous_toFun := D.radialDeformation_continuous.comp
    (((continuous_subtype_val.comp continuous_fst).mul continuous_const).subtype_mk _ |>.prodMk continuous_snd)
  map_zero_left x := by
    change D.radialPushList _ ⟨0 * (t : ℝ), _⟩ x = x
    have ht : (⟨0 * (t : ℝ), by constructor <;> simp⟩ : I) = 0 := Subtype.ext (zero_mul _)
    rw [ht]
    exact D.radialPushList_zero _ x
  map_one_left x := by
    change D.radialDeformation (⟨1 * (t : ℝ), _⟩, x) = D.radialDeformation (t, x)
    congr 2
    exact Subtype.ext (one_mul _)

/-- The compact geometric target at a positive intermediate radius. -/
def partialCore (t : I) : Set X :=
  {x | ∀ i, x ∉ (D.disks i).chart '' ball (0 : ℂ) (t : ℝ)}

private theorem diskRadialPush_preserves_radius (i j : Fin D.circleCount) (t : I)
    (x : D.CenterPunctured) (hx : x.val ∉ (D.disks j).chart '' ball (0 : ℂ) (t : ℝ)) :
    (D.diskRadialPush i t x).val ∉ (D.disks j).chart '' ball (0 : ℂ) (t : ℝ) := by
  change (D.disks i).radialPush t x.val ∉ _
  by_cases hij : i = j
  · subst j
    exact (D.disks i).radialPush_not_mem_radiusDisk t (x.property.2 i)
  · have hd : Disjoint (D.disks i).closedDisk (D.disks j).closedDisk := by
      simpa only [SmoothDiskNeighborhood.closedDisk_eq_closure_openDisk R] using D.disjoint_closures hij
    exact (D.disks i).radialPush_not_mem_disjoint_radiusDisk (D.disks j) hd t hx

theorem radialPushList_radius_deleted (l : List (Fin D.circleCount)) (t : I)
    (x : D.CenterPunctured) {j : Fin D.circleCount} (hj : j ∈ l) :
    (D.radialPushList l t x).val ∉ (D.disks j).chart '' ball (0 : ℂ) (t : ℝ) := by
  induction l with
  | nil => simp only [List.not_mem_nil] at hj
  | cons i l ih =>
      rcases List.mem_cons.mp hj with hji | hj
      · subst j
        exact (D.disks i).radialPush_not_mem_radiusDisk t ((D.radialPushList l t x).property.2 i)
      · exact D.diskRadialPush_preserves_radius i j t _ (ih hj)

/-- The entire punctured surface enters one fixed compact truncation by an injective map. -/
def partialCoreMap (t : I) : C(D.CenterPunctured, D.partialCore t) where
  toFun x := ⟨(D.partialRadialMap t x).val,
    fun i => D.radialPushList_radius_deleted _ t x (List.mem_finRange i)⟩
  continuous_toFun := (continuous_subtype_val.comp (D.partialRadialMap t).continuous).subtype_mk _

theorem partialCoreMap_injective (t : I) (ht : (t : ℝ) < 1) :
    Function.Injective (D.partialCoreMap t) := by
  intro x y h
  apply D.partialRadialMap_injective t ht
  exact Subtype.ext (congrArg (fun z : D.partialCore t => z.val) h)

/-- Forget the truncation while still avoiding all the same actual punctures. -/
def partialCoreInclusion (hP : D.punctures = ∅) (t : I) (ht : 0 < (t : ℝ)) :
    C(D.partialCore t, D.CenterPunctured) where
  toFun x := ⟨x.val, by simp [hP], fun i h => x.property i
    ⟨0, mem_ball_self ht, h.symm⟩⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

theorem partialCoreInclusion_comp (hP : D.punctures = ∅) (t : I) (ht : 0 < (t : ℝ)) :
    (D.partialCoreInclusion hP t ht).comp (D.partialCoreMap t) = D.partialRadialMap t := rfl

theorem partialCoreMap_homotopy_left_inverse (hP : D.punctures = ∅) (t : I)
    (ht : 0 < (t : ℝ)) :
    ((D.partialCoreInclusion hP t ht).comp (D.partialCoreMap t)).Homotopic
      (ContinuousMap.id D.CenterPunctured) :=
  ⟨(D.partialRadialHomotopy t).symm⟩

end FiniteRetainedBoundaryData
end LowDimensionalTopology.Geometry.Surfaces
