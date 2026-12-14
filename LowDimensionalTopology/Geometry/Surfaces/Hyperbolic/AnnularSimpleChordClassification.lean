/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsSimpleChordClassification
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularMirrorProductCover
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularShortestSeamChamberEndpoints
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularPairAllMirrorNielsenInvariance

/-! Classification of actual simple lifted arcs in the original Nielsen pants. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian


variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "P" => annularPairReflectionHalfPlaneData E r x hE hr hin hout
local notation "D" => HalfPlaneFuchsianGroup.cayleyData P
local notation "hNE" => annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
local notation "U" => HalfPlaneFuchsianGroup.cayleyCoordinate P ⁻¹' fuchsianNielsenCore D hNE
local notation "S" => annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
local notation "G" => annularPairReflectionGroup E r x (zero_lt_one.trans hE) hr
variable (K12 K23 K31 : HalfPlaneLine) (p12 p21 p23 p32 p31 p13 : ℍ)
local notation "C" => (![K12,K31,K23] : Fin 3 → HalfPlaneLine)

include hin hout in
private theorem annular_chamber_center :
    ∃ w ∈ annularClosedMirrorChamber E r x,
    (∀ i, (S i).normalTimeAt w ≠ 0) ∧
    ∀ i j, i ≠ j → ∀ y ∈ (S j).carrier, 0 < (S i).normalTimeAt w * (S i).normalTimeAt y := by
  obtain ⟨w,hw⟩ := (annular_three_mirror_open_gap E r x hE hr hin hout).2.2.1
  change 1 < ‖(w : ℂ)‖ ∧ ‖(w : ℂ)‖ < E ∧ r < ‖(w : ℂ) - (x : ℂ)‖ at hw
  have hw' : w ∈ annularClosedMirrorChamber E r x := ⟨hw.1.le,hw.2.1.le,hw.2.2.le⟩
  have hn (i : Fin 3) : (S i).normalTimeAt w ≠ 0 := by
    intro he
    have hm := ((S i).normalTimeAt_eq_zero_iff w).mp he
    fin_cases i
    · change ‖(w : ℂ) - ((0 : ℝ) : ℂ)‖ = 1 at hm
      rw [Complex.ofReal_zero,sub_zero] at hm
      exact hw.1.ne' hm
    · change ‖(w : ℂ) - ((0 : ℝ) : ℂ)‖ = E at hm
      rw [Complex.ofReal_zero,sub_zero] at hm
      exact hw.2.1.ne hm
    · exact hw.2.2.ne' hm
  obtain ⟨h01,h02,h12⟩ := annularPairReflectionMirrors_hDisjoint E r x hE hr hin hout
  have hd : Pairwise (fun i j => Disjoint (S i).carrier (S j).carrier) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · contradiction
    · exact h01.2.2
    · exact h02.2.2
    · exact h01.2.2.symm
    · contradiction
    · exact h12.2.2
    · exact h02.2.2.symm
    · exact h12.2.2.symm
    · contradiction
  refine ⟨w,hw',hn,?_⟩
  intro i j hij y hy
  have hy' := annularMirrors_carrier_subset_closedChamber E r x hE hr hin hout j hy
  have hn' : (S i).normalTimeAt y ≠ 0 :=
    fun he => disjoint_right.mp (hd hij) hy (((S i).normalTimeAt_eq_zero_iff y).mp he)
  apply lt_of_le_of_ne _ (mul_ne_zero (hn i) hn').symm
  rw [annularClosedMirrorChamber_iff_normal_signs E r x hE hr] at hw' hy'
  fin_cases i
  · exact mul_nonneg_of_nonpos_of_nonpos hw'.1 hy'.1
  · exact mul_nonneg hw'.2.1 hy'.2.1
  · exact mul_nonneg_of_nonpos_of_nonpos hw'.2.2 hy'.2.2

theorem annularSixFeet_pantsMirrorRegion
    (h12 : (S 0).OrthogonalAt K12 p12) (h21 : (S 1).OrthogonalAt K12 p21)
    (h23 : (S 1).OrthogonalAt K23 p23) (h32 : (S 2).OrthogonalAt K23 p32)
    (h31 : (S 2).OrthogonalAt K31 p31) (h13 : (S 0).OrthogonalAt K31 p13) :
    ∃ w, PantsMirrorRegion U G S C w := by
  obtain ⟨w,hw,hn,hs⟩ := annular_chamber_center E r x hE hr hin hout
  obtain ⟨hu,_,hc⟩ := annularPairOriginalNielsenLift_properties E r x hE hr hin hout
  refine ⟨w,hu,hc.isPreconnected,annularPairReflectionGroup_discrete E r x hE hr hin hout,
    ?_,annularPairMirrors_preserve_originalNielsenLift E r x hE hr hin hout,
    ?_,annularPairReflectionGroup_mirrors_normalize E r x (zero_lt_one.trans hE) hr,
    hn,hs,?_,?_,?_,?_⟩
  · intro g hg
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact annularPairNativeGroup_preserves_originalNielsenLift E r x hE hr hin hout ⟨g,hg⟩ z hz
    · intro z hz
      exact ⟨g.symm z,annularPairNativeGroup_preserves_originalNielsenLift E r x hE hr hin hout
        ⟨g⁻¹,(G).inv_mem hg⟩ z hz,g.apply_symm_apply _⟩
  · intro i j
    have h := annularMirrorProduct_native_mem E r x (zero_lt_one.trans hE) hr i j
    rw [← reflectionProductSL_native] at h
    exact h
  · obtain ⟨h₀,h₂,h₁⟩ := annularSixFeet_axes_originalNielsen_frontier E r x hE hr hin hout
      K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  · have h := annularSixFeet_original_cuff_axis_images_pairwise_disjoint E r x hE hr hin hout
      K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
    intro i j hij
    exact disjoint_left.mpr (fun _ ha hb =>
      disjoint_left.mp (h hij) (mem_image_of_mem _ ha) (mem_image_of_mem _ hb))
  · intro i j hj
    fin_cases i <;> fin_cases j
    · exact ⟨_,h12⟩
    · exact ⟨_,h21⟩
    · contradiction
    · exact ⟨_,h13⟩
    · contradiction
    · exact ⟨_,h31⟩
    · contradiction
    · exact ⟨_,h23⟩
    · exact ⟨_,h32⟩
  · intro z hz h
    obtain ⟨Q,hv,hs',_⟩ := annularSixFeet_exists_rightHexagon_area E r x hE hr hin hout
      K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
    have hch := annularClosedMirrorChamber_mem_of_normal_products E r x hE hr w z hw
      (fun i hi => hn i (((S i).normalTimeAt_eq_zero_iff _).mpr hi)) h
    rcases annularSixFeet_originalFrontier_chamber_mem_cuff_axis E r x hE hr hin hout
      K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
      Q hv hs' z hz hch with h' | h' | h'
    · exact ⟨0,h'⟩
    · exact ⟨2,h'⟩
    · exact ⟨1,h'⟩

/-- A single element of the actual two-generator subgroup classifies
both complete boundary lifts of each simple chord. -/
theorem annularSixFeet_simple_chord
    (h12 : (S 0).OrthogonalAt K12 p12) (h21 : (S 1).OrthogonalAt K12 p21)
    (h23 : (S 1).OrthogonalAt K23 p23) (h32 : (S 2).OrthogonalAt K23 p32)
    (h31 : (S 2).OrthogonalAt K31 p31) (h13 : (S 0).OrthogonalAt K31 p13)
    (A B L : HalfPlaneLine) (hs : SimpleLineModulo G L)
    (hA : A.carrier ⊆ frontier U) (hB : B.carrier ⊆ frontier U)
    (hd : Disjoint A.carrier B.carrier) {u v : ℍ} (hu : u ∈ A.carrier) (hv : v ∈ B.carrier)
    (huL : u ∈ L.carrier) (hvL : v ∈ L.carrier) :
    ∃ a ∈ G, StandardPantsPair S C (a '' A.carrier) (a '' B.carrier) := by
  obtain ⟨w,h⟩ := annularSixFeet_pantsMirrorRegion E r x hE hr hin hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  exact h.simple_chord A B L hs hA hB hd hu hv huL hvL

end LowDimensionalTopology.Geometry.Hyperbolic
