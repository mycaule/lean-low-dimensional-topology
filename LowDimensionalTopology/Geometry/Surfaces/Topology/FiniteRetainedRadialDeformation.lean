module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.FiniteRetainedConformalPresentation
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Piecewise
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Continuity

/-!
# Radial deformation of the original finite retained disk deletion

Each actual smooth coordinate disk is pushed radially to its retained circle.
The deformation fixes the complement of its open disk and avoids its center.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Metric Topology unitInterval
open scoped ContinuousMap

namespace LowDimensionalTopology.Geometry.Surfaces
namespace SmoothDiskNeighborhood

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    (d : SmoothDiskNeighborhood R.toRiemannSurface)

/-- The actual center of the given coordinate disk. -/
def center : X := d.chart 0

/-- The center belongs to the disk being removed. -/
theorem center_mem_openDisk : d.center ∈ d.openDisk :=
  ⟨0, mem_ball_self zero_lt_one, rfl⟩

/-- The open coordinate disk is open in the original carrier. -/
theorem isOpen_openDisk : IsOpen d.openDisk := by
  exact d.chart.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans d.closedBall_subset_source)

/-- The actual closed coordinate disk is closed. -/
theorem isClosed_closedDisk : IsClosed d.closedDisk := by
  let := R.t2Space
  exact (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
    (d.chart.continuousOn.mono d.closedBall_subset_source) |>.isClosed

private theorem mem_target_of_mem_closedDisk {x : X} (hx : x ∈ d.closedDisk) :
    x ∈ d.chart.target := by
  obtain ⟨z, hz, rfl⟩ := hx
  exact d.chart.map_source (d.closedBall_subset_source hz)

private theorem inverse_mem_closedBall {x : X} (hx : x ∈ d.closedDisk) :
    d.chart.symm x ∈ closedBall (0 : ℂ) 1 := by
  obtain ⟨z, hz, rfl⟩ := hx
  simpa only [d.chart.left_inv (d.closedBall_subset_source hz)] using hz

private theorem inverse_ne_zero {x : X} (hx : x ∈ d.closedDisk)
    (hne : x ≠ d.center) : d.chart.symm x ≠ 0 := by
  intro h
  apply hne
  exact (d.chart.right_inv (d.mem_target_of_mem_closedDisk hx)).symm.trans
    (congrArg d.chart h)

/-- Linear interpolation of radius from the actual positive radius to one. -/
def radialCoordinate (t : I) (z : ℂ) : ℂ :=
  ((1 - (t : ℝ)) + (t : ℝ) / ‖z‖) • z

private theorem radialCoordinate_scale_nonneg (t : I) (z : ℂ) :
    0 ≤ (1 - (t : ℝ)) + (t : ℝ) / ‖z‖ :=
  add_nonneg (sub_nonneg.mpr t.property.2) (div_nonneg t.property.1 (norm_nonneg _))

private theorem radialCoordinate_norm (t : I) {z : ℂ} (hz : z ≠ 0) :
    ‖radialCoordinate t z‖ = (1 - (t : ℝ)) * ‖z‖ + (t : ℝ) := by
  rw [radialCoordinate, norm_smul,
    Real.norm_of_nonneg (radialCoordinate_scale_nonneg t z), add_mul,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

private theorem radialCoordinate_mem_closedBall (t : I) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : radialCoordinate t z ∈ closedBall (0 : ℂ) 1 := by
  apply mem_closedBall_zero_iff.mpr
  by_cases hzero : z = 0
  · simp [hzero, radialCoordinate]
  · rw [radialCoordinate_norm t hzero]
    have hle := mem_closedBall_zero_iff.mp hz
    have hn := mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hle)
    nlinarith

private theorem radialCoordinate_ne_zero (t : I) {z : ℂ} (hz : z ≠ 0)
    (hle : ‖z‖ ≤ 1) : radialCoordinate t z ≠ 0 := by
  apply norm_pos_iff.mp
  rw [radialCoordinate_norm t hz]
  have hp := norm_pos_iff.mpr hz
  have hn := mul_nonneg t.property.1 (sub_nonneg.mpr hle)
  nlinarith

@[simp] theorem radialCoordinate_zero (z : ℂ) : radialCoordinate 0 z = z := by
  simp [radialCoordinate]

private theorem radialCoordinate_fixed (t : I) {z : ℂ} (hz : ‖z‖ = 1) :
    radialCoordinate t z = z := by
  simp [radialCoordinate, hz]

/-- The literal radial interpolation on the original carrier, extended by the
identity outside the closed coordinate disk. -/
def radialPush (t : I) (x : X) : X := by
  classical
  exact if x ∈ d.closedDisk then d.chart (radialCoordinate t (d.chart.symm x)) else x

@[simp] theorem radialPush_zero (x : X) : d.radialPush 0 x = x := by
  classical
  by_cases hx : x ∈ d.closedDisk
  · simp only [radialPush, ite_eq_left hx, radialCoordinate_zero]
    exact d.chart.right_inv (d.mem_target_of_mem_closedDisk hx)
  · simp [radialPush, hx]

/-- Every point outside the actual open disk is fixed throughout the deformation. -/
theorem radialPush_fixed (t : I) {x : X} (hx : x ∉ d.openDisk) :
    d.radialPush t x = x := by
  classical
  by_cases hc : x ∈ d.closedDisk
  · have hball := d.inverse_mem_closedBall hc
    have hnot : d.chart.symm x ∉ ball (0 : ℂ) 1 := by
      intro h
      exact hx ⟨d.chart.symm x, h, d.chart.right_inv (d.mem_target_of_mem_closedDisk hc)⟩
    have hnorm : ‖d.chart.symm x‖ = 1 := le_antisymm
      (mem_closedBall_zero_iff.mp hball) (not_lt.mp (fun h => hnot (mem_ball_zero_iff.mpr h)))
    rw [radialPush, ite_eq_left hc, radialCoordinate_fixed t hnorm]
    exact d.chart.right_inv (d.mem_target_of_mem_closedDisk hc)
  · simp [radialPush, hc]

/-- Points in the actual closed disk remain in that disk. -/
theorem radialPush_mem_closedDisk (t : I) {x : X} (hx : x ∈ d.closedDisk) :
    d.radialPush t x ∈ d.closedDisk := by
  classical
  rw [radialPush, ite_eq_left hx]
  exact ⟨_, radialCoordinate_mem_closedBall t (d.inverse_mem_closedBall hx), rfl⟩

/-- The deformation never reaches the removed center from another point. -/
theorem radialPush_ne_center (t : I) {x : X} (hne : x ≠ d.center) :
    d.radialPush t x ≠ d.center := by
  classical
  by_cases hx : x ∈ d.closedDisk
  · rw [radialPush, ite_eq_left hx]
    intro h
    apply radialCoordinate_ne_zero t (d.inverse_ne_zero hx hne)
      (mem_closedBall_zero_iff.mp (d.inverse_mem_closedBall hx))
    exact d.chart.injOn
      (d.closedBall_subset_source (radialCoordinate_mem_closedBall t (d.inverse_mem_closedBall hx)))
      (d.closedBall_subset_source (mem_closedBall_self zero_le_one)) h
  · simpa [radialPush, hx] using hne

/-- At time one the actual disk interior has been removed. -/
theorem radialPush_one_not_mem_openDisk {x : X} (hne : x ≠ d.center) :
    d.radialPush 1 x ∉ d.openDisk := by
  classical
  by_cases hx : x ∈ d.closedDisk
  · rw [radialPush, ite_eq_left hx]
    have hnorm : ‖radialCoordinate 1 (d.chart.symm x)‖ = 1 := by
      rw [radialCoordinate_norm 1 (d.inverse_ne_zero hx hne)]
      simp
    rintro ⟨z, hz, he⟩
    have he' := d.chart.injOn
      (d.closedBall_subset_source (ball_subset_closedBall hz))
      (d.closedBall_subset_source (radialCoordinate_mem_closedBall 1 (d.inverse_mem_closedBall hx))) he
    rw [he', mem_ball_zero_iff, hnorm] at hz
    exact (lt_irrefl (1 : ℝ)) hz
  · have hnot : x ∉ d.openDisk := by
      rintro ⟨z, hz, rfl⟩
      exact hx ⟨z, ball_subset_closedBall hz, rfl⟩
    simpa only [d.radialPush_fixed 1 hnot] using hnot

/-- Joint continuity on the original carrier with just the actual center removed.
The two formulas agree on the genuine coordinate circle. -/
theorem radialPush_continuousOn :
    ContinuousOn (fun p : I × X => d.radialPush p.1 p.2)
      {p | p.2 ≠ d.center} := by
  classical
  let C : Set (I × X) := {p | p.2 ∈ d.closedDisk}
  have hC : IsClosed C := d.isClosed_closedDisk.preimage continuous_snd
  have hinner : IsOpen {p : I × X | p.2 ∈ d.openDisk} :=
    d.isOpen_openDisk.preimage continuous_snd
  have hsub : {p : I × X | p.2 ∈ d.openDisk} ⊆ C := by
    rintro p ⟨z, hz, he⟩
    exact ⟨z, ball_subset_closedBall hz, he⟩
  change ContinuousOn (fun p : I × X =>
    if p ∈ C then d.chart (radialCoordinate p.1 (d.chart.symm p.2)) else p.2) _
  apply ContinuousOn.if
  · intro p hp
    have hpc : p.2 ∈ d.closedDisk := hC.frontier_subset hp.2
    have hnot : p.2 ∉ d.openDisk := by
      intro hin
      have hi0 : p ∈ interior {q : I × X | q.2 ∈ d.openDisk} := by
        rw [hinner.interior_eq]
        exact hin
      have hi : p ∈ interior C := interior_mono hsub hi0
      exact hp.2.2 hi
    have hfix := d.radialPush_fixed p.1 hnot
    simpa only [radialPush, ite_eq_left hpc] using hfix
  · rw [show closure {p : I × X | p ∈ C} = C from hC.closure_eq]
    have hc : ContinuousOn (fun p : I × X => d.chart.symm p.2)
        ({p | p.2 ≠ d.center} ∩ C) :=
      d.chart.continuousOn_symm.comp continuous_snd.continuousOn
        (fun p hp => d.mem_target_of_mem_closedDisk hp.2)
    have ht : ContinuousOn (fun p : I × X => (p.1 : ℝ))
        ({p | p.2 ≠ d.center} ∩ C) :=
      (continuous_subtype_val.comp continuous_fst).continuousOn
    have hr : ContinuousOn (fun p : I × X => radialCoordinate p.1 (d.chart.symm p.2))
        ({p | p.2 ≠ d.center} ∩ C) := by
      apply ((continuousOn_const.sub ht).add (ht.div hc.norm ?_)).smul hc
      intro p hp
      exact norm_ne_zero_iff.mpr (d.inverse_ne_zero hp.2 hp.1)
    exact d.chart.continuousOn.comp hr (fun p hp => d.closedBall_subset_source
      (radialCoordinate_mem_closedBall p.1 (d.inverse_mem_closedBall hp.2)))
  · exact continuous_snd.continuousOn

/-- Points outside the closed support cannot be reached from another point. -/
theorem radialPush_ne_of_not_mem_closedDisk (t : I) {x y : X}
    (hy : y ∉ d.closedDisk) (hxy : x ≠ y) : d.radialPush t x ≠ y := by
  classical
  by_cases hx : x ∈ d.closedDisk
  · intro he
    exact hy (he ▸ d.radialPush_mem_closedDisk t hx)
  · simpa only [radialPush, ite_eq_right hx] using hxy

/-- A disjoint actual disk stays deleted while this disk is pushed. -/
theorem radialPush_not_mem_disjoint_openDisk
    (e : SmoothDiskNeighborhood R.toRiemannSurface)
    (hde : Disjoint d.closedDisk e.closedDisk) (t : I) {x : X}
    (hx : x ∉ e.openDisk) : d.radialPush t x ∉ e.openDisk := by
  classical
  by_cases hc : x ∈ d.closedDisk
  · rintro ⟨z, hz, he⟩
    exact disjoint_left.mp hde (d.radialPush_mem_closedDisk t hc)
      ⟨z, ball_subset_closedBall hz, he⟩
  · simpa only [radialPush, ite_eq_right hc] using hx

end SmoothDiskNeighborhood

namespace FiniteRetainedBoundaryData

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    (D : FiniteRetainedBoundaryData R)

/-- The literal original closed surface minus its punctures and the actual
centers of precisely those disks whose circles are retained. -/
abbrev CenterPunctured : Type :=
  {x : X // x ∉ (D.punctures : Set X) ∧ ∀ i, x ≠ (D.disks i).center}

private theorem closedDisk_disjoint {i j : Fin D.circleCount} (hij : i ≠ j) :
    Disjoint (D.disks i).closedDisk (D.disks j).closedDisk := by
  simpa only [SmoothDiskNeighborhood.closedDisk_eq_closure_openDisk R] using
    D.disjoint_closures hij

theorem puncture_not_mem_closedDisk {x : X} (hx : x ∈ (D.punctures : Set X))
    (i : Fin D.circleCount) : x ∉ (D.disks i).closedDisk := by
  rw [SmoothDiskNeighborhood.closedDisk_eq_closure_openDisk R]
  exact disjoint_left.mp (D.punctures_disjoint_closures i) hx

theorem other_center_not_mem_closedDisk {i j : Fin D.circleCount} (hij : i ≠ j) :
    (D.disks j).center ∉ (D.disks i).closedDisk := by
  intro h
  exact disjoint_left.mp (D.closedDisk_disjoint hij) h
    (by
      rw [SmoothDiskNeighborhood.closedDisk_eq_closure_openDisk R]
      exact subset_closure (D.disks j).center_mem_openDisk)

/-- The retained carrier includes in the same closed surface with these finitely
many actual points removed. -/
def centerPuncturedInclusion : C(D.Carrier, D.CenterPunctured) where
  toFun x := ⟨x.val, x.property.1, fun i h =>
    x.property.2 i (h ▸ (D.disks i).center_mem_openDisk)⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- One actual coordinate deformation, preserving every removed puncture and
every other actual disk center. -/
def diskRadialPush (i : Fin D.circleCount) (t : I)
    (x : D.CenterPunctured) : D.CenterPunctured := by
  refine ⟨(D.disks i).radialPush t x.val, ?_, ?_⟩
  · intro hp
    apply (D.disks i).radialPush_ne_of_not_mem_closedDisk t
      (puncture_not_mem_closedDisk D hp i) ?_ rfl
    intro he
    exact x.property.1 (he ▸ hp)
  · intro j
    by_cases hij : i = j
    · subst j
      exact (D.disks i).radialPush_ne_center t (x.property.2 i)
    · exact (D.disks i).radialPush_ne_of_not_mem_closedDisk t
        (other_center_not_mem_closedDisk D hij) (x.property.2 j)

/-- Joint continuity is inherited from the genuine single-disk deformation. -/
theorem diskRadialPush_continuous (i : Fin D.circleCount) :
    Continuous (fun p : I × D.CenterPunctured => D.diskRadialPush i p.1 p.2) := by
  apply Continuous.subtype_mk
  exact (D.disks i).radialPush_continuousOn.comp_continuous
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    (fun p => p.2.property.2 i)

@[simp] theorem diskRadialPush_zero (i : Fin D.circleCount) (x : D.CenterPunctured) :
    D.diskRadialPush i 0 x = x :=
  Subtype.ext ((D.disks i).radialPush_zero x.val)

/-- Every point of the full retained carrier, including every boundary circle,
is fixed by each elementary deformation. -/
theorem diskRadialPush_fixed (i : Fin D.circleCount) (t : I) (x : D.Carrier) :
    D.diskRadialPush i t (D.centerPuncturedInclusion x) = D.centerPuncturedInclusion x :=
  Subtype.ext ((D.disks i).radialPush_fixed t (x.property.2 i))

private theorem diskRadialPush_preserves_deleted (i j : Fin D.circleCount) (t : I)
    (x : D.CenterPunctured) (hx : x.val ∉ (D.disks j).openDisk) :
    (D.diskRadialPush i t x).val ∉ (D.disks j).openDisk := by
  change (D.disks i).radialPush t x.val ∉ _
  by_cases hij : i = j
  · subst j
    simpa only [(D.disks i).radialPush_fixed t hx] using hx
  · exact (D.disks i).radialPush_not_mem_disjoint_openDisk (D.disks j)
      (D.closedDisk_disjoint hij) t hx

/-- Finite composition at one common time; at every time it fixes the entire
original retained carrier. -/
def radialPushList : List (Fin D.circleCount) → I → D.CenterPunctured → D.CenterPunctured
  | [], _, x => x
  | i :: l, t, x => D.diskRadialPush i t (radialPushList l t x)

private theorem radialPushList_continuous (l : List (Fin D.circleCount)) :
    Continuous (fun p : I × D.CenterPunctured => D.radialPushList l p.1 p.2) := by
  induction l with
  | nil => exact continuous_snd
  | cons i l ih =>
      exact (D.diskRadialPush_continuous i).comp (continuous_fst.prodMk ih)

@[simp] theorem radialPushList_zero (l : List (Fin D.circleCount)) (x : D.CenterPunctured) :
    D.radialPushList l 0 x = x := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [radialPushList, ih, diskRadialPush_zero]

private theorem radialPushList_fixed (l : List (Fin D.circleCount)) (t : I) (x : D.Carrier) :
    D.radialPushList l t (D.centerPuncturedInclusion x) = D.centerPuncturedInclusion x := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [radialPushList, ih, diskRadialPush_fixed]

theorem radialPushList_one_deleted (l : List (Fin D.circleCount))
    (x : D.CenterPunctured) {j : Fin D.circleCount} (hj : j ∈ l) :
    (D.radialPushList l 1 x).val ∉ (D.disks j).openDisk := by
  induction l with
  | nil => simp only [List.not_mem_nil] at hj
  | cons i l ih =>
      rcases List.mem_cons.mp hj with hji | hj
      · subst j
        exact (D.disks i).radialPush_one_not_mem_openDisk
          ((D.radialPushList l 1 x).property.2 i)
      · exact D.diskRadialPush_preserves_deleted i j 1 _ (ih hj)

/-- The real finite-disk deformation on the same punctured closed surface. -/
def radialDeformation (p : I × D.CenterPunctured) : D.CenterPunctured :=
  D.radialPushList (List.finRange D.circleCount) p.1 p.2

/-- Joint continuity includes the actual retained circles. -/
theorem radialDeformation_continuous : Continuous D.radialDeformation :=
  D.radialPushList_continuous _

/-- The endpoint is a point of the original retained deletion subtype. -/
def radialRetraction : C(D.CenterPunctured, D.Carrier) where
  toFun x := ⟨(D.radialDeformation (1, x)).val,
    (D.radialDeformation (1, x)).property.1,
    fun j => radialPushList_one_deleted D _ x (List.mem_finRange j)⟩
  continuous_toFun := ((continuous_subtype_val.comp D.radialDeformation_continuous).comp
    (continuous_const.prodMk continuous_id)).subtype_mk _

@[simp] theorem radialRetraction_inclusion (x : D.Carrier) :
    D.radialRetraction (D.centerPuncturedInclusion x) = x :=
  Subtype.ext (congrArg (fun y : D.CenterPunctured => y.val)
    (radialPushList_fixed D (List.finRange D.circleCount) 1 x))

/-- The actual strong deformation fixes every point of the retained carrier. -/
def radialStrongDeformation : ContinuousMap.HomotopyRel
    (ContinuousMap.id D.CenterPunctured)
    (D.centerPuncturedInclusion.comp D.radialRetraction)
    (range D.centerPuncturedInclusion) where
  toFun := D.radialDeformation
  continuous_toFun := D.radialDeformation_continuous
  map_zero_left x := D.radialPushList_zero _ x
  map_one_left _ := rfl
  prop' := by
    rintro t _ ⟨x, rfl⟩
    exact D.radialPushList_fixed _ t x

/-- Finite deletion with retained circles has the same actual homotopy type as
the original closed surface minus its punctures and the actual disk centers. -/
def homotopyEquivCenterPunctured : D.Carrier ≃ₕ D.CenterPunctured where
  toFun := D.centerPuncturedInclusion
  invFun := D.radialRetraction
  left_inv := by
    have he : D.radialRetraction.comp D.centerPuncturedInclusion =
        ContinuousMap.id D.Carrier := ContinuousMap.ext D.radialRetraction_inclusion
    rw [he]
  right_inv := ⟨D.radialStrongDeformation.toHomotopy.symm⟩

/-- Exactly the finite punctures and the actual coordinate disk centers. -/
def centerPunctures : Finset X := by
  classical
  exact D.punctures ∪ Finset.univ.image (fun i => (D.disks i).center)

/-- This is the ordinary finite-point complement in the same closed surface. -/
def centerPuncturedHomeomorph : D.CenterPunctured ≃ₜ ↥((D.centerPunctures : Set X)ᶜ) := by
  classical
  refine Homeomorph.setCongr
    (s := {x : X | x ∉ (D.punctures : Set X) ∧ ∀ i, x ≠ (D.disks i).center})
    (t := (D.centerPunctures : Set X)ᶜ) ?_
  ext x
  simp only [centerPunctures, Finset.coe_union, Finset.coe_image, Finset.coe_univ,
    Set.image_univ, mem_compl_iff, mem_union, Finset.mem_coe, mem_range, not_or, not_exists]
  constructor
  · rintro ⟨hp, hc⟩
    exact ⟨hp, fun i h => hc i h.symm⟩
  · rintro ⟨hp, hc⟩
    exact ⟨hp, fun i h => hc i h.symm⟩

end FiniteRetainedBoundaryData

/-- A genuine retained conformal deletion presentation gives a homotopy
equivalence from the same original surface to a finite-point complement of
the same closed Riemann surface. No finite-generation assumption is supplied. -/
theorem HasFiniteRetainedConformalPresentation.exists_homotopyEquiv_finitePuncture
    {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S}
    {A : RiemannAtlas U} (h : HasFiniteRetainedConformalPresentation U A) :
    ∃ X : Type, ∃ tX : TopologicalSpace X,
      letI := tX
      ∃ (_R : ClosedRiemannSurface X) (P : Finset X), Nonempty (S ≃ₕ ↥((P : Set X)ᶜ)) := by
  obtain ⟨X, tX, R, D, E, e, hE, he, hei⟩ := h
  let := tX
  refine ⟨X, tX, R, D.centerPunctures, ⟨?_⟩⟩
  exact E.symm.toHomotopyEquiv.trans
    (D.homotopyEquivCenterPunctured.trans D.centerPuncturedHomeomorph.toHomotopyEquiv)

end LowDimensionalTopology.Geometry.Surfaces
