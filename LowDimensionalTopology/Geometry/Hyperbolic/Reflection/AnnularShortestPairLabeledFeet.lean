/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularShortestPairTargetChamber
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularShortestSeamCuffEndpoints

/-! The complete original native endpoint minimum, with its source on an
original mirror, has exactly the two projected six-foot endpoints specified
by its ordered cuff labels. The actual original endpoint projections persist
when the target reflection is undone. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian Surfaces LowDimensionalTopology.Geometry.Polygon
variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "P" => annularPairReflectionHalfPlaneData E r x hE hr hin hout
local notation "D" => HalfPlaneFuchsianGroup.cayleyData P
local notation "hNE" => annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
local notation "M" => threeBoundaryQuotientModel D
  (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
local notation "K" => HalfPlaneFuchsianGroup.cayleyCoordinate P ⁻¹' fuchsianNielsenCore D hNE
local notation "S" => annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
local notation "J" => annularPairDiscQuotientReflection E r x hE hr hin hout
variable (K12 K23 K31 : HalfPlaneLine) (p12 p21 p23 p32 p31 p13 : ℍ)
local notation "L" => (![K12, K31, K23] : Fin 3 → HalfPlaneLine)
local notation "B" => (fun i : Fin 3 => HyperbolicSurfaceModel.halfPlaneCover M '' HalfPlaneLine.carrier (L i))
local notation "F" => (![![p12, p12, p21], ![p13, p13, p31], ![p23, p32, p23]] : Fin 3 → Fin 3 → ℍ)

/-- For a genuine shortest pair whose source lies on an original mirror,
the two actual projected endpoints are the specific six feet determined by
the two unchanged cuff labels. The target reflection used to enter the
chamber does not change its actual projected endpoint. -/
theorem annularSixFeet_native_shortest_pair_endpoints_of_source_mem_mirror
    (h12 : (S 0).OrthogonalAt K12 p12) (h21 : (S 1).OrthogonalAt K12 p21)
    (h23 : (S 1).OrthogonalAt K23 p23) (h32 : (S 2).OrthogonalAt K23 p32)
    (h31 : (S 2).OrthogonalAt K31 p31) (h13 : (S 0).OrthogonalAt K31 p13)
    (Q : RightHexagon) (hvertex : Q.vertex = ![p12, p21, p23, p32, p31, p13])
    (hside : Q.side = ![K12, S 1, K23, S 2, K31, S 0])
    (i j : Fin 3) (hij : i ≠ j) (u v : ℍ)
    (hu : u ∈ (L i).carrier) (hv : (M).halfPlaneCover v ∈ B j)
    (l : Fin 3) (hul : u ∈ (S l).carrier)
    (hmin : ∀ a ∈ (M).halfPlaneCover ⁻¹' B i,
      ∀ b ∈ (M).halfPlaneCover ⁻¹' B j, dist u v ≤ dist a b) :
    (M).halfPlaneCover u = (M).halfPlaneCover (F i j) ∧
      (M).halfPlaneCover v = (M).halfPlaneCover (F j i) := by
  have hBj := annularSixFeet_reflection_preserves_cuff_axis_image E r x hE hr hin hout
    K12 K23 K31 p12 p23 p13 h12 h23 h13 j
  have hpres (k : Fin 3) : (S k).reflection '' ((M).halfPlaneCover ⁻¹' B j) ⊆
      (M).halfPlaneCover ⁻¹' B j := by
    rintro _ ⟨z, hz, rfl⟩
    change (M).halfPlaneCover ((S k).reflection z) ∈ B j
    rw [← annularPairDiscQuotientReflection_halfPlaneCover_mirror E r x hE hr hin hout]
    exact hBj ▸ mem_image_of_mem J hz
  obtain ⟨w, hw, hwB, hwC, hwmin⟩ := annularMirrors_shortest_pair_exists_target_mem_chamber
    E r x hE hr hin hout ((M).halfPlaneCover ⁻¹' B i) ((M).halfPlaneCover ⁻¹' B j)
    u v (mem_image_of_mem (M).halfPlaneCover hu) hv
    (annularMirrors_carrier_subset_closedChamber E r x hE hr hin hout l hul) l hul hpres hmin
  obtain ⟨hfront, hBF⟩ := annularSixFeet_original_cuff_images_subset_frontier E r x hE hr hin hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  have hwF : w ∈ frontier K := by
    rw [← hfront]
    exact hBF j hwB
  have hwAxes := annularSixFeet_originalFrontier_chamber_mem_cuff_axis E r x hE hr hin hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13 Q hvertex hside w hwF hwC
  have hdisj := annularSixFeet_original_cuff_axis_images_pairwise_disjoint E r x hE hr hin hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  have hwL : w ∈ (L j).carrier := by
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, w ∈ (L k).carrier := by
      rcases hwAxes with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨2, h⟩
      · exact ⟨1, h⟩
    have hkj : k = j := by
      by_contra hn
      exact disjoint_left.mp (hdisj hn) (mem_image_of_mem (M).halfPlaneCover hk) hwB
    simpa only [hkj] using hk
  have huw : u ≠ w := by
    rintro rfl
    exact disjoint_left.mp (hdisj hij) (mem_image_of_mem (M).halfPlaneCover hu) hwB
  obtain ⟨N, huN, hwN⟩ := (L i).exists_common_perpendicular_of_minimizing_endpoints (L j)
    u w hu hwL huw (fun a ha b hb => hwmin a (mem_image_of_mem (M).halfPlaneCover ha)
      b (mem_image_of_mem (M).halfPlaneCover hb))
  have hinj : Function.Injective (![p12, p21, p23, p32, p31, p13] : Fin 6 → ℍ) :=
    hvertex ▸ Q.vertex_injective
  have hfeet : u = F i j ∧ w = F j i := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact (S 0).common_perpendicular_feet_eq K12 K31 N p12 p13 u w
        (hinj.ne (by decide : (0 : Fin 6) ≠ 5)) h12 h13 huN hwN
    · exact (S 1).common_perpendicular_feet_eq K12 K23 N p21 p23 u w
        (hinj.ne (by decide : (1 : Fin 6) ≠ 2)) h21 h23 huN hwN
    · exact (S 0).common_perpendicular_feet_eq K31 K12 N p13 p12 u w
        (hinj.ne (by decide : (5 : Fin 6) ≠ 0)) h13 h12 huN hwN
    · exact (hij rfl).elim
    · exact (S 2).common_perpendicular_feet_eq K31 K23 N p31 p32 u w
        (hinj.ne (by decide : (4 : Fin 6) ≠ 3)) h31 h32 huN hwN
    · exact (S 1).common_perpendicular_feet_eq K23 K12 N p23 p21 u w
        (hinj.ne (by decide : (2 : Fin 6) ≠ 1)) h23 h21 huN hwN
    · exact (S 2).common_perpendicular_feet_eq K23 K31 N p32 p31 u w
        (hinj.ne (by decide : (3 : Fin 6) ≠ 4)) h32 h31 huN hwN
    · exact (hij rfl).elim
  have hwMirror : ∃ k : Fin 3, w ∈ (S k).carrier := by
    rw [hfeet.2]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact ⟨0, h13.1⟩
    · exact ⟨1, h23.1⟩
    · exact ⟨0, h12.1⟩
    · exact (hij rfl).elim
    · exact ⟨2, h32.1⟩
    · exact ⟨1, h21.1⟩
    · exact ⟨2, h31.1⟩
    · exact (hij rfl).elim
  obtain ⟨k, hk⟩ := hwMirror
  have hwfix : J ((M).halfPlaneCover w) = (M).halfPlaneCover w := by
    rw [annularPairDiscQuotientReflection_halfPlaneCover_mirror E r x hE hr hin hout k,
      ((S k).reflection_fixed_iff w).mpr hk]
  have hvproj : (M).halfPlaneCover v = (M).halfPlaneCover w := by
    rcases hw with he | he
    · rw [he]
    · have he' : (M).halfPlaneCover w = J ((M).halfPlaneCover v) := by
        rw [he, ← annularPairDiscQuotientReflection_halfPlaneCover_mirror E r x hE hr hin hout]
      have h := congrArg J he'
      rw [annularPairDiscQuotientReflection_involutive E r x hE hr hin hout] at h
      exact h.symm.trans hwfix
  exact ⟨congrArg (M).halfPlaneCover hfeet.1, hvproj.trans (congrArg (M).halfPlaneCover hfeet.2)⟩

end LowDimensionalTopology.Geometry.Hyperbolic
