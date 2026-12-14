/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCrossingSpeed
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.ConnectedInvariantAxisCrossing
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.AxisPeriodicGeodesic

/-! Disjoint complete cuff lines keep their side under arbitrary continuous
traversals. These barriers locate the genuine deformed axis inside one period. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

private theorem connected_nonzero_mul_pos {K : Set ℍ} (hK : IsConnected K)
    (f : ℍ → ℝ) (hf : ContinuousOn f K) (hne : ∀ z ∈ K, f z ≠ 0)
    {z w : ℍ} (hz : z ∈ K) (hw : w ∈ K) : 0 < f z * f w := by
  by_contra hn
  have hle : f z * f w ≤ 0 := not_lt.mp hn
  rcases (hne z hz).lt_or_gt with hzneg | hzpos
  · have hwpos : 0 < f w := by
      rcases (hne w hw).lt_or_gt with hwneg | hwpos
      · have := mul_pos_of_neg_of_neg hzneg hwneg
        linarith
      · exact hwpos
    obtain ⟨u, hu, hfu⟩ := hK.2.intermediate_value hz hw hf ⟨hzneg.le, hwpos.le⟩
    exact hne u hu hfu
  · have hwneg : f w < 0 := by
      rcases (hne w hw).lt_or_gt with hwneg | hwpos
      · exact hwneg
      · have := mul_pos hzpos hwpos
        linarith
    obtain ⟨u, hu, hfu⟩ := hK.2.intermediate_value hw hz hf ⟨hwneg.le, hzpos.le⟩
    exact hne u hu hfu

/-- All points of a disjoint complete cuff line lie on the same strict side. -/
theorem stripClock_same_side (A B : Deck)
    (hdis : Disjoint (range (stripClock A)) (range (stripClock B)))
    {z w : ℍ} (hz : z ∈ range (stripClock A)) (hw : w ∈ range (stripClock A)) :
    0 < (B⁻¹ • z).re * (B⁻¹ • w).re := by
  apply connected_nonzero_mul_pos (isConnected_range (stripClock_isHGeodesicParam A).1.continuous)
    (fun z : ℍ => (B⁻¹ • z).re) (by fun_prop) ?_ hz hw
  intro u hu he
  exact disjoint_left.mp hdis hu ((stripClock_iff B u).mpr he)

/-- A genuine geodesic crossing has opposite real side signs. -/
theorem strip_crossing_mul_neg {γ : ℝ → ℍ} (hγ : IsHGeodesicParam γ) (B : Deck)
    {x a b : ℝ} (hx : γ x ∈ range (stripClock B)) (hne : range γ ≠ range (stripClock B))
    (ha : a < x) (hb : x < b) : (B⁻¹ • γ a).re * (B⁻¹ • γ b).re < 0 := by
  have he := strip_crossing_opposite hγ B hx hne ha hb
  have hna := strip_crossing_ne hγ B hx hne ha.ne
  have hnb := strip_crossing_ne hγ B hx hne hb.ne'
  rcases hna.lt_or_gt with hla | hga <;> rcases hnb.lt_or_gt with hlb | hgb
  · norm_num [stripSpeed, stripSide, hla, hlb] at he
  · exact mul_neg_of_neg_of_pos hla hgb
  · exact mul_neg_of_pos_of_neg hga hlb
  · norm_num [stripSpeed, stripSide, not_lt.mpr hga.le, not_lt.mpr hgb.le] at he

private theorem mul_neg_of_same_signs {a b c d : ℝ}
    (hab : a * b < 0) (hac : 0 < a * c) (hbd : 0 < b * d) : c * d < 0 := by
  rcases mul_neg_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hc : 0 < c := (mul_pos_iff.mp hac).resolve_right (fun h => ha.not_gt h.1) |>.2
    have hd : d < 0 := (mul_pos_iff.mp hbd).resolve_left (fun h => hb.not_gt h.1) |>.2
    exact mul_neg_of_pos_of_neg hc hd
  · have hc : c < 0 := (mul_pos_iff.mp hac).resolve_left (fun h => ha.not_gt h.1) |>.2
    have hd : 0 < d := (mul_pos_iff.mp hbd).resolve_right (fun h => hb.not_gt h.1) |>.2
    exact mul_neg_of_neg_of_pos hc hd

/-- A continuous path connecting the outer two disjoint lines crosses every
intermediate cuff met by one genuine geodesic in the same order. -/
theorem continuous_path_crosses_intermediate_stripClock
    {γ : ℝ → ℍ} (hγ : IsHGeodesicParam γ) (A B C : Deck)
    {x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : γ x ∈ range (stripClock A)) (hy : γ y ∈ range (stripClock B))
    (hz : γ z ∈ range (stripClock C)) (hne : range γ ≠ range (stripClock B))
    (hAB : Disjoint (range (stripClock A)) (range (stripClock B)))
    (hCB : Disjoint (range (stripClock C)) (range (stripClock B)))
    (δ : ℝ → ℍ) {a b : ℝ} (hab : a ≤ b) (hδ : ContinuousOn δ (Icc a b))
    (ha : δ a ∈ range (stripClock A)) (hb : δ b ∈ range (stripClock C)) :
    ∃ u ∈ Icc a b, δ u ∈ range (stripClock B) := by
  have hleft := stripClock_same_side A B hAB hx ha
  have hright := stripClock_same_side C B hCB hz hb
  have hold := strip_crossing_mul_neg hγ B hy hne hxy hyz
  have hnew := mul_neg_of_same_signs hold hleft hright
  let f : ℝ → ℝ := fun t => (B⁻¹ • δ t).re
  have hf : ContinuousOn f (Icc a b) :=
    (UpperHalfPlane.continuous_re.comp (continuous_const_smul B⁻¹)).comp_continuousOn hδ
  rcases mul_neg_iff.mp hnew with ⟨hga, hlb⟩ | ⟨hla, hgb⟩
  · have hnf : ContinuousOn (fun t => -f t) (Icc a b) := hf.neg
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc hab hnf ⟨neg_nonpos.mpr hga.le, neg_nonneg.mpr hlb.le⟩
    exact ⟨u, hu, (stripClock_iff B _).mpr (neg_eq_zero.mp he)⟩
  · obtain ⟨u, hu, he⟩ := intermediate_value_Icc hab hf ⟨hla.le, hgb.le⟩
    exact ⟨u, hu, (stripClock_iff B _).mpr he⟩

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
