/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicCopyChambers
public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.HorocyclicRegions

/-! The two distinct actual chambers incident to an isolated complete
vertical cut line lie on opposite physical sides. This is a statement
about the whole genuine chambers, without a side or orientation label as
an input. Local connectedness follows from the actual convex half-ball.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

/-- Actual adjacent chambers occupying one common strict convex side of
an isolated vertical cut line are the same entire chamber. -/
theorem native_adjacent_chambers_eq_of_common_side
    (K : Set ℍ) (u : ℍ) (O : Set ℍ) (hO : IsOpen O) (huO : u ∈ O)
    (hOK : O ∩ K = (HalfPlaneLine.vertical 0).carrier)
    (C D : Set ℍ) (hC : C ∈ nativeCutAdjacentComponents K u)
    (hD : D ∈ nativeCutAdjacentComponents K u)
    (S : Set ℍ) (hS : HConvex S) (hSL : Disjoint S (HalfPlaneLine.vertical 0).carrier)
    (hCS : C ⊆ S) (hDS : D ⊆ S) : C = D := by
  obtain ⟨c, hcK, hcC, huC⟩ := hC
  obtain ⟨d, hdK, hdD, huD⟩ := hD
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds huO)
  let H := Metric.ball u r ∩ S
  have hH : HConvex H := by
    intro a ha b hb w hw
    exact ⟨hConvex_metric_ball u r a ha.1 b hb.1 hw, hS a ha.2 b hb.2 hw⟩
  obtain ⟨v, hvB, hvC⟩ := mem_closure_iff.mp huC (Metric.ball u r)
    Metric.isOpen_ball (Metric.mem_ball_self hr)
  obtain ⟨w, hwB, hwD⟩ := mem_closure_iff.mp huD (Metric.ball u r)
    Metric.isOpen_ball (Metric.mem_ball_self hr)
  have hvH : v ∈ H := ⟨hvB, hCS hvC⟩
  have hwH : w ∈ H := ⟨hwB, hDS hwD⟩
  have hHK : H ⊆ Kᶜ := by
    intro z hz hzK
    have hzL : z ∈ (HalfPlaneLine.vertical 0).carrier := hOK.le ⟨hrO hz.1, hzK⟩
    exact disjoint_left.mp hSL hz.2 hzL
  have hHC : H ⊆ connectedComponentIn Kᶜ v :=
    hH.isPreconnected.subset_connectedComponentIn hvH hHK
  have hvC' : v ∈ connectedComponentIn Kᶜ c := hcC.symm.le hvC
  have hwD' : w ∈ connectedComponentIn Kᶜ d := hdD.symm.le hwD
  exact hcC.symm.trans ((connectedComponentIn_eq hvC').trans
    ((connectedComponentIn_eq (hHC hwH)).trans
      ((connectedComponentIn_eq hwD').symm.trans hdD)))

/-- Distinct entire actual chambers incident to a normalized complete
cuff axis occupy opposite strict half-planes. No pointwise side witness
or chosen left/right label is assumed. -/
theorem native_adjacent_chambers_opposite_real_sides
    (K : Set ℍ) (haxis : (HalfPlaneLine.vertical 0).carrier ⊆ K)
    (u : ℍ) (O : Set ℍ) (hO : IsOpen O) (huO : u ∈ O)
    (hOK : O ∩ K = (HalfPlaneLine.vertical 0).carrier)
    (C D : Set ℍ) (hC : C ∈ nativeCutAdjacentComponents K u)
    (hD : D ∈ nativeCutAdjacentComponents K u) (hne : C ≠ D) :
    (C ⊆ {z : ℍ | z.re < 0} ∧ D ⊆ {z : ℍ | 0 < z.re}) ∨
      (C ⊆ {z : ℍ | 0 < z.re} ∧ D ⊆ {z : ℍ | z.re < 0}) := by
  have hcases (C : Set ℍ) (hC : C ∈ nativeCutAdjacentComponents K u) :
      C ⊆ {z : ℍ | z.re < 0} ∨ C ⊆ {z : ℍ | 0 < z.re} := by
    obtain ⟨c, _hcK, hcC, _huC⟩ := hC
    have hpre : IsPreconnected C := hcC ▸ isPreconnected_connectedComponentIn
    have hsub : C ⊆ {z : ℍ | z.re < 0} ∪ {z : ℍ | 0 < z.re} := by
      intro z hz
      have hzK : z ∈ Kᶜ := connectedComponentIn_subset Kᶜ c (hcC.symm.le hz)
      exact lt_or_gt_of_ne (fun he => hzK (haxis he))
    exact hpre.subset_or_subset (isOpen_lt UpperHalfPlane.continuous_re continuous_const)
      (isOpen_lt continuous_const UpperHalfPlane.continuous_re)
      (disjoint_left.mpr fun z hn hp =>
        lt_asymm (show z.re < 0 from hn) (show 0 < z.re from hp)) hsub
  have hneg : HConvex {z : ℍ | z.re < 0} := hReCutLt_hConvex 0
  have hpos : HConvex {z : ℍ | 0 < z.re} := by
    let z := metricProbe 1 1 (by norm_num)
    have hz : 0 < z.re := by norm_num [z, metricProbe]
    rw [← openHHalfPlane_vertical_right 0 z hz]
    exact openHHalfPlane_hConvex (.vertical 0) z hz.ne'
  have hnegdis : Disjoint {z : ℍ | z.re < 0} (HalfPlaneLine.vertical 0).carrier :=
    disjoint_left.mpr fun _ hn he => hn.ne he
  have hposdis : Disjoint {z : ℍ | 0 < z.re} (HalfPlaneLine.vertical 0).carrier :=
    disjoint_left.mpr fun _ hp he => hp.ne' he
  rcases hcases C hC with hCn | hCp <;> rcases hcases D hD with hDn | hDp
  · exact (hne (native_adjacent_chambers_eq_of_common_side K u O hO huO hOK
      C D hC hD _ hneg hnegdis hCn hDn)).elim
  · exact Or.inl ⟨hCn, hDp⟩
  · exact Or.inr ⟨hCp, hDn⟩
  · exact (hne (native_adjacent_chambers_eq_of_common_side K u O hO huO hOK
      C D hC hD _ hpos hposdis hCp hDp)).elim

end LowDimensionalTopology.Geometry.Teichmuller
