/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalInwardCuffGluing
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.OpenLineCoincidence

/-!
# Actual two-sector tiling at inward geodesic pants seams

An inward full-period frame identifies the actual regular kernel germ on
every point of its entire boundary axis. A side-reversing analytic gluing
then gives complementary actual interior germs. The two actual closed
sectors cover a neighborhood and meet exactly on the physical axis.
This is the local geometry for a quotient seam chart, not an assertion
that the whole finite quotient atlas has been assembled.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Surfaces TauCeti.UpperHalfPlane

/-- A frame already chosen from the actual inward side gives the exact
open and closed region germs, without changing that period frame. -/
theorem native_regular_boundary_germ_in_inward_frame
    (I : Set ℍ) (hI : IsOpen I) (hreg : interior (closure I) = I)
    (L : HalfPlaneLine) (hLF : L.carrier ⊆ frontier I)
    (hloc : ∀ x ∈ frontier I, ∃ N : HalfPlaneLine,
      ∀ᶠ y in 𝓝 x, y ∈ frontier I ↔ y ∈ N.carrier)
    (B : PSL(2, ℝ)) (hBaxis : L.carrier = {z : ℍ | (B • z).re = 0})
    (hBin : ∀ z ∈ I, 0 < (B • z : ℍ).re) (x : ℍ) (hx : x ∈ L.carrier) :
    (∀ᶠ y in 𝓝 x, y ∈ I ↔ 0 < (B • y : ℍ).re) ∧
      ∀ᶠ y in 𝓝 x, y ∈ closure I ↔ 0 ≤ (B • y : ℍ).re := by
  obtain ⟨N, hN⟩ := hloc x (hLF hx)
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp hN
  have hLN : L = N := halfPlaneLine_eq_of_open_segment N L (Metric.ball x a)
    Metric.isOpen_ball ⟨x, hx, Metric.mem_ball_self ha⟩ (by
      rintro y ⟨hyL, hyball⟩
      exact (hball hyball).mp (hLF hyL))
  rw [← hLN] at hN
  obtain ⟨m, t, hm, hLine, hOpen⟩ := native_regular_open_line_germ hI hreg (hLF hx) L hN
  obtain ⟨b, hb, hball'⟩ := Metric.mem_nhds_iff.mp hOpen
  obtain ⟨u, hub, huI⟩ := mem_closure_iff.mp (frontier_subset_closure (hLF hx))
    (Metric.ball x b) Metric.isOpen_ball (Metric.mem_ball_self hb)
  have hu : inner ℝ m (halfPlaneKleinCoordinate u) < t := (hball' hub).mp huI
  have huL : u ∉ L.carrier := fun hh => hu.ne ((hLine u).mp hh)
  have hBimage : (fun z : ℍ => B • z) '' L.carrier = (HalfPlaneLine.vertical 0).carrier := by
    apply subset_antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact (Set.ext_iff.mp hBaxis z).mp hz
    · intro z hz
      refine ⟨B⁻¹ • z, ?_, smul_inv_smul B z⟩
      rw [hBaxis]
      change (B • B⁻¹ • z : ℍ).re = 0
      change z.re = 0 at hz
      simpa only [smul_inv_smul] using hz
  obtain ⟨hBo, hBc⟩ := L.PSL_normalized_sides u huL B hBimage (hBin u huI)
  have ho := native_open_halfPlane_eq_lt L m t hLine u hu
  have hc := native_closed_halfPlane_eq_le L m t hm hLine u hu
  have hClosed := Auxiliary.Topology.angular_closure_germ (A := I)
    (B := {y : ℍ | inner ℝ m (halfPlaneKleinCoordinate y) < t}) (x := x) hOpen
  rw [native_support_cut_closure hm t] at hClosed
  constructor
  · filter_upwards [hOpen] with y hy
    exact hy.trans (by simpa only [ho, mem_ofPred_eq] using hBo y)
  · filter_upwards [hClosed] with y hy
    exact hy.trans (by simpa only [hc, mem_ofPred_eq] using hBc y)

private theorem cyclicBoundaryLift_nonneg_iff (t : ℝ) (z : ℍ) :
    0 ≤ (cyclicBoundaryLift t • z : ℍ).re ↔ z.re ≤ 0 := by
  rw [← not_lt, cyclicBoundaryLift_negative_iff, not_lt]

/-- The actual two closed sectors cover a neighborhood of a seam point
and meet precisely on the genuine physical cuff axis. Both actual open
interiors are exchanged with the other's actual exterior. -/
theorem native_inward_seam_sector_tiling
    (I J : Set ℍ) (L N : HalfPlaneLine) (B C : PSL(2, ℝ))
    (hI : IsOpen I) (hJ : IsOpen J)
    (hIreg : interior (closure I) = I) (hJreg : interior (closure J) = J)
    (hLF : L.carrier ⊆ frontier I) (hNF : N.carrier ⊆ frontier J)
    (hIloc : ∀ x ∈ frontier I, ∃ A : HalfPlaneLine,
      ∀ᶠ y in 𝓝 x, y ∈ frontier I ↔ y ∈ A.carrier)
    (hJloc : ∀ x ∈ frontier J, ∃ A : HalfPlaneLine,
      ∀ᶠ y in 𝓝 x, y ∈ frontier J ↔ y ∈ A.carrier)
    (hBaxis : L.carrier = {z : ℍ | (B • z).re = 0})
    (hCaxis : N.carrier = {z : ℍ | (C • z).re = 0})
    (hBin : ∀ z ∈ I, 0 < (B • z : ℍ).re)
    (hCin : ∀ z ∈ J, 0 < (C • z : ℍ).re)
    (t : ℝ) (x : ℍ) (hx : x ∈ L.carrier) :
    let T : ℍ → ℍ := fun z => (C⁻¹ * cyclicBoundaryLift t * B) • z
    ∀ᶠ y in 𝓝 x,
      (y ∈ I ↔ T y ∉ closure J) ∧ (y ∈ closure I ↔ T y ∉ J) ∧
      (y ∈ closure I ∨ T y ∈ closure J) ∧
      ((y ∈ closure I ∧ T y ∈ closure J) ↔ y ∈ L.carrier) := by
  let T : ℍ → ℍ := fun z => (C⁻¹ * cyclicBoundaryLift t * B) • z
  have hCT (z : ℍ) : C • T z = cyclicBoundaryLift t • B • z := by
    simp only [T, mul_smul, smul_inv_smul]
  have hxC : T x ∈ N.carrier := by
    rw [hCaxis]
    change (C • T x : ℍ).re = 0
    rw [hCT]
    have hh : (B • x : ℍ).re = 0 := (Set.ext_iff.mp hBaxis x).mp hx
    have hn : ¬ (cyclicBoundaryLift t • B • x : ℍ).re < 0 := by
      rw [cyclicBoundaryLift_negative_iff, hh]
      exact lt_irrefl 0
    have hp : ¬ 0 < (cyclicBoundaryLift t • B • x : ℍ).re := by
      rw [cyclicBoundaryLift_positive_iff, hh]
      exact lt_irrefl 0
    exact le_antisymm (not_lt.mp hp) (not_lt.mp hn)
  obtain ⟨hIo, hIc⟩ := native_regular_boundary_germ_in_inward_frame
    I hI hIreg L hLF hIloc B hBaxis hBin x hx
  obtain ⟨hJo, hJc⟩ := native_regular_boundary_germ_in_inward_frame
    J hJ hJreg N hNF hJloc C hCaxis hCin (T x) hxC
  have hT : Continuous T := continuous_const_smul _
  filter_upwards [hIo, hIc, hT.continuousAt.eventually hJo, hT.continuousAt.eventually hJc]
    with y hyo hyc htyo htyc
  rw [hCT, cyclicBoundaryLift_positive_iff] at htyo
  rw [hCT, cyclicBoundaryLift_nonneg_iff] at htyc
  change (y ∈ I ↔ T y ∉ closure J) ∧ (y ∈ closure I ↔ T y ∉ J) ∧
    (y ∈ closure I ∨ T y ∈ closure J) ∧
    ((y ∈ closure I ∧ T y ∈ closure J) ↔ y ∈ L.carrier)
  rw [hyo, hyc, htyo, htyc, hBaxis]
  simp only [mem_ofPred_eq, not_le, not_lt]
  refine ⟨trivial, trivial, le_total 0 _, ?_⟩
  constructor
  · rintro ⟨h₀, h₁⟩
    exact le_antisymm h₁ h₀
  · intro hh
    rw [hh]
    exact ⟨le_rfl, le_rfl⟩

end LowDimensionalTopology.Geometry.Hyperbolic
