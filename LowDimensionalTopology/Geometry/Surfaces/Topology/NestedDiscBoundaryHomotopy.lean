/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LeanPool.GraphMinor.Surface.Collar
public import LeanPool.GraphMinor.Surface.Disc
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.MetricSpace.Thickening

/-! A parametrized boundary of a closed disc can be moved through the actual
annulus towards the boundary of a specified interior closed disc. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open GraphMinor.Surface

/-- A genuine closed disc is contractible in its inherited topology. -/
theorem closedDisc_contractibleSpace
    {S : Type*} [TopologicalSpace S] {D : Set S} (hD : IsClosedDisc D) :
    ContractibleSpace D := by
  let : ContractibleSpace ClosedUnitDisc :=
    convex_closedUnitDisc.contractibleSpace ⟨0, zero_mem_closedUnitDisc⟩
  exact hD.some.symm.contractibleSpace

/-- A circle contained in an actual closed disc inside a region is nullhomotopic
in that same region. -/
theorem closedDisc_circle_nullhomotopic_in_set
    {S : Type*} [TopologicalSpace S] {D Z : Set S}
    (hD : IsClosedDisc D) (hDZ : D ⊆ Z) (f : C(Circle, Z))
    (hf : ∀ z, (f z).val ∈ D) : f.Nullhomotopic := by
  let : ContractibleSpace D := closedDisc_contractibleSpace hD
  let fD : C(Circle, D) := ⟨fun z => ⟨(f z).val, hf z⟩,
    (continuous_subtype_val.comp f.continuous).subtype_mk _⟩
  let ι : C(D, Z) := ⟨fun x => ⟨x.val, hDZ x.property⟩, continuous_subtype_val.subtype_mk _⟩
  exact ((id_nullhomotopic D).comp_left fD).comp_right ι

/-- An open neighbourhood of the image of the unit circle contains the image
of a slightly larger concentric circle, for the given continuous disc chart. -/
theorem exists_collar_radius_in_open
    {S : Type*} [TopologicalSpace S] {c : ℂ → S}
    (hc : ContinuousOn c (closedBall 0 2)) {U : Set S} (hU : IsOpen U)
    (hunit : c '' sphere 0 1 ⊆ U) :
    ∃ r : ℝ, 1 < r ∧ r < 2 ∧ c '' sphere 0 r ⊆ U := by
  let V : Set ℂ := ball 0 2 ∩ c ⁻¹' U
  have hV : IsOpen V :=
    (hc.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball hU
  have hsub : sphere (0 : ℂ) 1 ⊆ V := by
    intro z hz
    have hn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    exact ⟨mem_ball_zero_iff.mpr (by linarith), hunit (mem_image_of_mem c hz)⟩
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hV hsub
  let a : ℝ := min (δ / 2) (1 / 2)
  have ha : 0 < a := lt_min (by linarith) (by norm_num)
  have haδ : a < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ha1 : a < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨1 + a, by linarith, by linarith, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hzn : ‖z‖ = 1 + a := mem_sphere_zero_iff_norm.mp hz
  let w : ℂ := ((1 + a)⁻¹ : ℝ) • z
  have hwn : ‖w‖ = 1 := by
    dsimp only [w]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hzn]
    exact inv_mul_cancel₀ (by linarith)
  have hzw : z = (1 + a) • w := by
    dsimp only [w]
    rw [smul_smul, mul_inv_cancel₀ (by linarith : 1 + a ≠ 0), one_smul]
  have hdiff : (1 + a) • w - w = a • w := by simp only [add_smul, one_smul]; abel
  have hdist : dist z w < δ := by
    rw [dist_eq_norm, hzw, hdiff, norm_smul, hwn, mul_one,
      Real.norm_of_nonneg ha.le]
    exact haδ
  exact (hthick (mem_thickening_iff.mpr ⟨w, mem_sphere_zero_iff_norm.mpr hwn, hdist⟩)).2

/-- The whole original parametrization of the outer boundary is homotopic,
inside the literal region between two nested discs, to a circle lying in any
specified open neighbourhood of the inner boundary. -/
theorem closedDisc_boundary_homotopy_near_inner
    {S : Type*} [TopologicalSpace S] {C D : Set S}
    (hC : IsClosedDisc C) (hD : IsClosedDisc D)
    (hCD : C ⊆ D \ discBd D) (f : C(Circle, S))
    (hf : range f ⊆ discBd D) {U : Set S} (hU : IsOpen U)
    (hCU : discBd C ⊆ U) :
    ∃ g : C(Circle, S), ∃ H : f.Homotopy g,
      (∀ p, H p ∈ D \ C) ∧ ∀ z, g z ∈ U := by
  obtain ⟨p⟩ := hC.isOArc_discBd
  obtain ⟨c, c', hc, hc', hm, _hm', hl, hr, hinner, houter, hp⟩ :=
    exists_disc_collar hC hD hCD p
  have hunit : c '' sphere 0 1 ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    let w : Circle := ⟨z, by change z ∈ sphere (0 : ℂ) 1; exact hz⟩
    exact hCU (by rw [show c z = (p w).val from hp w]; exact (p w).property)
  obtain ⟨r, hr1, hr2, hrU⟩ := exists_collar_radius_in_open hc hU hunit
  have hfD (z : Circle) : f z ∈ D := discBd_subset D (hf (mem_range_self z))
  let v : C(Circle, ℂ) := ⟨fun z => c' (f z), hc'.comp_continuous f.continuous hfD⟩
  have hvn (z : Circle) : ‖v z‖ = 2 := by
    obtain ⟨w, hw, he⟩ : f z ∈ c '' sphere 0 2 := by
      rw [houter]
      exact hf (mem_range_self z)
    change ‖c' (f z)‖ = 2
    rw [← he, hl (sphere_subset_closedBall hw)]
    exact mem_sphere_zero_iff_norm.mp hw
  let ρ : unitInterval → ℝ := fun t => 2 + (t : ℝ) * (r - 2)
  have hρ (t : unitInterval) : 1 < ρ t ∧ ρ t ≤ 2 := by
    dsimp only [ρ]
    have h0 := t.property.1
    have h1 := t.property.2
    constructor <;> nlinarith
  let a : unitInterval × Circle → ℂ := fun q => (ρ q.1 / 2) • v q.2
  have hac : Continuous a := by dsimp only [a, ρ]; fun_prop
  have han (q : unitInterval × Circle) : ‖a q‖ = ρ q.1 := by
    dsimp only [a]
    rw [norm_smul, Real.norm_of_nonneg (by linarith [(hρ q.1).1]), hvn]
    ring
  have ham (q : unitInterval × Circle) : a q ∈ closedBall (0 : ℂ) 2 :=
    mem_closedBall_zero_iff.mpr (by rw [han]; exact (hρ q.1).2)
  let G : C(unitInterval × Circle, S) := ⟨fun q => c (a q), hc.comp_continuous hac ham⟩
  let g : C(Circle, S) := ⟨fun z => G (1, z), G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hG0 (z : Circle) : G (0, z) = f z := by
    change c ((ρ 0 / 2) • c' (f z)) = f z
    have hzero : ρ 0 / 2 = 1 := by norm_num [ρ]
    rw [hzero, one_smul]
    exact hr (hfD z)
  let H : f.Homotopy g := ⟨G, hG0, fun _ => rfl⟩
  refine ⟨g, H, ?_, ?_⟩
  · intro q
    change c (a q) ∈ D \ C
    refine ⟨hm (ham q), ?_⟩
    intro hmem
    obtain ⟨w, hw, he⟩ : c (a q) ∈ c '' closedBall 0 1 := hinner.symm ▸ hmem
    have hw2 : w ∈ closedBall (0 : ℂ) 2 := closedBall_subset_closedBall (by norm_num) hw
    have heq : w = a q := hl.injOn hw2 (ham q) he
    have hn := mem_closedBall_zero_iff.mp hw
    rw [heq, han] at hn
    exact (not_le_of_gt (hρ q.1).1) hn
  · intro z
    apply hrU
    refine ⟨a (1, z), ?_, rfl⟩
    rw [mem_sphere_zero_iff_norm, han]
    simp [ρ]

end LowDimensionalTopology.Geometry.Surfaces
