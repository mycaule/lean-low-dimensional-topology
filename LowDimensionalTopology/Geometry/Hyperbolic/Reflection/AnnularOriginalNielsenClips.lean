module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalBoundaryWords
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularNielsenMirrorClips
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularMirrorCommonPerpendiculars
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.DisjointLineNormalSigns
public import LowDimensionalTopology.Geometry.Polygon.Hexagon.HexagonPolygonAdapters

/-! Unconditional six-foot clips and perpendicular support sides of the
same original annular Nielsen lift. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian LowDimensionalTopology.Geometry.Polygon

/-- A continuous signed line coordinate cannot change sign on a connected
set disjoint from that same actual line. -/
theorem HalfPlaneLine.normalTimeAt_mul_pos_of_preconnected (L : HalfPlaneLine)
    {K : Set ℍ} (hK : IsPreconnected K) (hdisj : Disjoint L.carrier K)
    {p q : ℍ} (hp : p ∈ K) (hq : q ∈ K) :
    0 < L.normalTimeAt p * L.normalTimeAt q := by
  have hn (z : ℍ) (hz : z ∈ K) : L.normalTimeAt z ≠ 0 := by
    intro he
    exact disjoint_left.mp hdisj ((L.normalTimeAt_eq_zero_iff z).mp he) hz
  have hf : Continuous (fun z : ℍ => L.normalTimeAt p * L.normalTimeAt z) :=
    continuous_const.mul L.normalTimeAt_continuous
  by_contra hab
  have hle : L.normalTimeAt p * L.normalTimeAt q ≤ 0 := le_of_not_gt hab
  have hpos : 0 < L.normalTimeAt p * L.normalTimeAt p := mul_self_pos.mpr (hn p hp)
  obtain ⟨z, hz, he⟩ := hK.intermediate_value hq hp hf.continuousOn ⟨hle, hpos.le⟩
  exact mul_ne_zero (hn p hp) (hn z hz) he

/-- A point of the closure off the same frontier line specifies its actual
support side for every point of the open connected region. -/
theorem HalfPlaneLine.normalTimeAt_mul_pos_of_frontier (L : HalfPlaneLine)
    {K : Set ℍ} (hoK : IsOpen K) (hcK : IsPreconnected K)
    (hfront : L.carrier ⊆ frontier K)
    {z v : ℍ} (hz : z ∈ K) (hv : v ∈ closure K) (hvL : v ∉ L.carrier) :
    0 < L.normalTimeAt z * L.normalTimeAt v := by
  have hdisj : Disjoint L.carrier K := by
    apply disjoint_left.mpr
    intro p hp hpK
    have hpf := hfront hp
    rw [hoK.frontier_eq] at hpf
    exact hpf.2 hpK
  have hnz : L.normalTimeAt z ≠ 0 := by
    intro he
    exact disjoint_left.mp hdisj ((L.normalTimeAt_eq_zero_iff z).mp he) hz
  have hnv : L.normalTimeAt v ≠ 0 := fun he => hvL ((L.normalTimeAt_eq_zero_iff v).mp he)
  have hsub : K ⊆ {p : ℍ | 0 ≤ L.normalTimeAt z * L.normalTimeAt p} := by
    intro p hp
    exact (L.normalTimeAt_mul_pos_of_preconnected hcK hdisj hz hp).le
  have hclosed : IsClosed {p : ℍ | 0 ≤ L.normalTimeAt z * L.normalTimeAt p} :=
    isClosed_le continuous_const (continuous_const.mul L.normalTimeAt_continuous)
  have hle : 0 ≤ L.normalTimeAt z * L.normalTimeAt v := closure_minimal hsub hclosed hv
  exact lt_of_le_of_ne hle (Ne.symm (mul_ne_zero hnz hnv))

variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "P" => annularPairReflectionHalfPlaneData E r x hE hr hin hout
local notation "D" => HalfPlaneFuchsianGroup.cayleyData P
local notation "hNE" => annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
local notation "K" =>
  HalfPlaneFuchsianGroup.cayleyCoordinate P ⁻¹' fuchsianNielsenCore D hNE
local notation "S" => annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr

/-- The three complete original common perpendiculars are on the original
core frontier, now without a boundary-word hypothesis. -/
theorem annularSixFeet_axes_originalNielsen_frontier
    (K12 K23 K31 : HalfPlaneLine) (p12 p21 p23 p32 p31 p13 : ℍ)
    (h12 : (S 0).OrthogonalAt K12 p12) (h21 : (S 1).OrthogonalAt K12 p21)
    (h23 : (S 1).OrthogonalAt K23 p23) (h32 : (S 2).OrthogonalAt K23 p32)
    (h31 : (S 2).OrthogonalAt K31 p31) (h13 : (S 0).OrthogonalAt K31 p13) :
    K12.carrier ⊆ frontier K ∧ K23.carrier ⊆ frontier K ∧ K31.carrier ⊆ frontier K :=
  annularSixFeet_axes_subset_originalNielsenLift_frontier E r x hE hr hin hout
    (annularDiscPeripheralWords_boundaryHyperbolic E r x hE hr hin hout)
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13

/-- The actual six feet give the exact same original Nielsen mirror clips,
without assuming the boundary-recognition clause. -/
theorem annularSixFeet_originalNielsen_mirror_clips
    (K12 K23 K31 : HalfPlaneLine) (p12 p21 p23 p32 p31 p13 : ℍ)
    (h12 : (S 0).OrthogonalAt K12 p12) (h21 : (S 1).OrthogonalAt K12 p21)
    (h23 : (S 1).OrthogonalAt K23 p23) (h32 : (S 2).OrthogonalAt K23 p32)
    (h31 : (S 2).OrthogonalAt K31 p31) (h13 : (S 0).OrthogonalAt K31 p13) :
    K ∩ (S 0).carrier = openHSegment p12 p13 ∧
      K ∩ (S 1).carrier = openHSegment p21 p23 ∧
      K ∩ (S 2).carrier = openHSegment p32 p31 :=
  annularSixFeet_originalNielsenLift_mirror_clips E r x hE hr hin hout
    (annularDiscPeripheralWords_boundaryHyperbolic E r x hE hr hin hout)
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13

/-- The original parameters themselves supply six actual feet, their complete
frontier axes, and all three exact original Nielsen mirror clips. -/
theorem annularPair_exists_originalNielsen_sixFeet :
    ∃ (K12 K23 K31 : HalfPlaneLine) (p12 p21 p23 p32 p31 p13 : ℍ),
      (S 0).OrthogonalAt K12 p12 ∧ (S 1).OrthogonalAt K12 p21 ∧
      (S 1).OrthogonalAt K23 p23 ∧ (S 2).OrthogonalAt K23 p32 ∧
      (S 2).OrthogonalAt K31 p31 ∧ (S 0).OrthogonalAt K31 p13 ∧
      (K12.carrier ⊆ frontier K ∧ K23.carrier ⊆ frontier K ∧ K31.carrier ⊆ frontier K) ∧
      (K ∩ (S 0).carrier = openHSegment p12 p13 ∧
        K ∩ (S 1).carrier = openHSegment p21 p23 ∧
        K ∩ (S 2).carrier = openHSegment p32 p31) := by
  obtain ⟨K12, K23, K31, p12, p21, p23, p32, p31, p13, h12, h21, h23, h32, h31, h13⟩ :=
    annularPairReflectionMirrors_exists_sixFeet E r x hE hr hin hout
  exact ⟨K12, K23, K31, p12, p21, p23, p32, p31, p13, h12, h21, h23, h32, h31, h13,
    annularSixFeet_axes_originalNielsen_frontier E r x hE hr hin hout
      K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13,
    annularSixFeet_originalNielsen_mirror_clips E r x hE hr hin hout
      K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13⟩

/-- The same original Nielsen lift lies on the indicated support side of
every perpendicular edge of a right hexagon made from those same six feet. -/
theorem annularSixFeet_originalNielsen_even_side_normal_pos
    (K12 K23 K31 : HalfPlaneLine) (p12 p21 p23 p32 p31 p13 : ℍ)
    (h12 : (S 0).OrthogonalAt K12 p12) (h21 : (S 1).OrthogonalAt K12 p21)
    (h23 : (S 1).OrthogonalAt K23 p23) (h32 : (S 2).OrthogonalAt K23 p32)
    (h31 : (S 2).OrthogonalAt K31 p31) (h13 : (S 0).OrthogonalAt K31 p13)
    (Q : RightHexagon) (hvertex : Q.vertex = ![p12, p21, p23, p32, p31, p13])
    (hside : Q.side = ![K12, S 1, K23, S 2, K31, S 0])
    (i : Fin 6) (hi : i = 0 ∨ i = 2 ∨ i = 4) (z : ℍ) (hz : z ∈ K) :
    0 < (Q.side i).normalTimeAt z * (Q.side i).normalTimeAt (Q.vertex (i + 2)) := by
  obtain ⟨hoK, _hnK, hcK⟩ := annularPairOriginalNielsenLift_properties E r x hE hr hin hout
  obtain ⟨hF12, hF23, hF31⟩ :=
    annularSixFeet_axes_originalNielsen_frontier E r x hE hr hin hout
      K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  have hfeet : ∀ j : Fin 6, Q.vertex j ∈ frontier K := by
    intro j
    rw [hvertex]
    fin_cases j
    · exact hF12 h12.2.1
    · exact hF12 h21.2.1
    · exact hF23 h23.2.1
    · exact hF23 h32.2.1
    · exact hF31 h31.2.1
    · exact hF31 h13.2.1
  have hfront : (Q.side i).carrier ⊆ frontier K := by
    rw [hside]
    rcases hi with rfl | rfl | rfl
    · exact hF12
    · exact hF23
    · exact hF31
  apply (Q.side i).normalTimeAt_mul_pos_of_frontier hoK hcK.isPreconnected hfront
    hz (frontier_subset_closure (hfeet (i + 2)))
  intro hv
  exact Q.polygonSeed_time_ne_zero i ((Q.side i).normalTimeAt_eq_zero_iff _ |>.mpr hv)

end LowDimensionalTopology.Geometry.Hyperbolic
