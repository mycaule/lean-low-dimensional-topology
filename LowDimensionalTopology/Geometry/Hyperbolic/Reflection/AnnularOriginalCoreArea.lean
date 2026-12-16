module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularCoreHexagonArea
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalChamberSupports
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalDirichletTransport

/-! The actual original annular Nielsen core is clipped by the genuine
six-foot hexagon. Its original Dirichlet area is at most two pi, completing
both clauses of the original boundary-recognition contract. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian LowDimensionalTopology.Geometry.Polygon

variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "P" => annularPairReflectionHalfPlaneData E r x hE hr hin hout
local notation "D" => HalfPlaneFuchsianGroup.cayleyData P
local notation "G" => annularPairReflectionGroup E r x (zero_lt_one.trans hE) hr
local notation "hNE" => annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
local notation "K" =>
  HalfPlaneFuchsianGroup.cayleyCoordinate P ⁻¹' fuchsianNielsenCore D hNE
local notation "S" => annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr

/-- The same original core inside its actual three-mirror chamber lies in
the genuine closed hexagon with those same six common-perpendicular feet. -/
theorem annularSixFeet_originalCore_chamber_subset_hexagon
    (K12 K23 K31 : HalfPlaneLine) (p12 p21 p23 p32 p31 p13 : ℍ)
    (h12 : (S 0).OrthogonalAt K12 p12) (h21 : (S 1).OrthogonalAt K12 p21)
    (h23 : (S 1).OrthogonalAt K23 p23) (h32 : (S 2).OrthogonalAt K23 p32)
    (h31 : (S 2).OrthogonalAt K31 p31) (h13 : (S 0).OrthogonalAt K31 p13)
    (Q : RightHexagon) (hvertex : Q.vertex = ![p12, p21, p23, p32, p31, p13])
    (hside : Q.side = ![K12, S 1, K23, S 2, K31, S 0]) :
    K ∩ annularClosedMirrorChamber E r x ⊆
      {z : ℍ | discToClosedModel (halfPlaneToDisc z) ∈ Q.toDiscPolygon.closedCarrier} := by
  intro z hz
  apply Q.mem_closedCarrier_of_side_normals z
  intro i
  by_cases hi : i = 0 ∨ i = 2 ∨ i = 4
  · exact (annularSixFeet_originalNielsen_even_side_normal_pos E r x hE hr hin hout
      K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
      Q hvertex hside i hi z hz.1).le
  · have ho : i = 1 ∨ i = 3 ∨ i = 5 := by fin_cases i <;> simp_all
    exact annularSixFeet_chamber_odd_side_normal_nonneg E r x hE hr hin hout
      K12 K23 K31 p12 p21 p23 p32 p31 p13 h21 h32 h13
      Q hvertex hside i ho z hz.2

/-- The actual original weak Dirichlet core clip is contained in the same
hexagon and its reflection in the actual original unit mirror. -/
theorem annularSixFeet_nativeClosedDirichlet_core_subset_doubleHexagon
    (K12 K23 K31 : HalfPlaneLine) (p12 p21 p23 p32 p31 p13 : ℍ)
    (h12 : (S 0).OrthogonalAt K12 p12) (h21 : (S 1).OrthogonalAt K12 p21)
    (h23 : (S 1).OrthogonalAt K23 p23) (h32 : (S 2).OrthogonalAt K23 p32)
    (h31 : (S 2).OrthogonalAt K31 p31) (h13 : (S 0).OrthogonalAt K31 p13)
    (Q : RightHexagon) (hvertex : Q.vertex = ![p12, p21, p23, p32, p31, p13])
    (hside : Q.side = ![K12, S 1, K23, S 2, K31, S 0]) :
    let C := {z : ℍ | discToClosedModel (halfPlaneToDisc z) ∈ Q.toDiscPolygon.closedCarrier}
    let σ := halfPlaneLineReflectionIsometry (HalfPlaneLine.circle 0 1 zero_lt_one)
    nativeClosedDirichlet G UpperHalfPlane.I ∩ K ⊆ C ∪ σ '' C := by
  let C := {z : ℍ | discToClosedModel (halfPlaneToDisc z) ∈ Q.toDiscPolygon.closedCarrier}
  let σ := halfPlaneLineReflectionIsometry (HalfPlaneLine.circle 0 1 zero_lt_one)
  change nativeClosedDirichlet G UpperHalfPlane.I ∩ K ⊆ C ∪ σ '' C
  have hclip := annularSixFeet_originalCore_chamber_subset_hexagon E r x hE hr hin hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13 Q hvertex hside
  have hσK : σ '' K = K :=
    annularPairFirstMirror_preserves_originalNielsenLift E r x hE hr hin hout
  intro z hz
  have hch := annular_four_bad_cap_complement_subset_doubleChamber E r x
    (annular_closedDirichlet_subset_four_cap_complement E r x hE hr hin hz.1)
  rcases hch with hch | ⟨u, hu, he⟩
  · exact Or.inl (hclip ⟨hz.2, hch⟩)
  · right
    have hzσ : σ z ∈ K := hσK ▸ mem_image_of_mem σ hz.2
    have hσz : σ z = u := by
      rw [← he]
      exact (HalfPlaneLine.circle 0 1 zero_lt_one).reflection_involutive u
    exact ⟨u, hclip ⟨hσz ▸ hzσ, hu⟩, he⟩

/-- The exact original annular Nielsen-core area bound for every original
Dirichlet center. No boundary-word, support, clip, or area certificate is assumed. -/
theorem annularOriginalNielsenCoreArea_le_two_pi
    (w : (D).domain.carrier) (hw : IsDirichletCenter D w) :
    fuchsianNielsenCoreArea D hNE (dirichletDomain D w) ≤ ENNReal.ofReal (2 * Real.pi) := by
  obtain ⟨K12, K23, K31, p12, p21, p23, p32, p31, p13, h12, h21, h23, h32, h31, h13⟩ :=
    annularPairReflectionMirrors_exists_sixFeet E r x hE hr hin hout
  obtain ⟨Q, hvertex, hside, _harea⟩ :=
    annularSixFeet_exists_rightHexagon_area E r x hE hr hin hout
      K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  let C := {z : ℍ | discToClosedModel (halfPlaneToDisc z) ∈ Q.toDiscPolygon.closedCarrier}
  let σ := halfPlaneLineReflectionIsometry (HalfPlaneLine.circle 0 1 zero_lt_one)
  calc
    fuchsianNielsenCoreArea D hNE (dirichletDomain D w) ≤
        volume (nativeClosedDirichlet G UpperHalfPlane.I ∩ K) :=
      annularOriginalNielsenCoreArea_le_nativeClosedDirichlet E r x hE hr hin hout w hw
    _ ≤ volume (C ∪ σ '' C) := measure_mono
      (annularSixFeet_nativeClosedDirichlet_core_subset_doubleHexagon E r x hE hr hin hout
        K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13 Q hvertex hside)
    _ ≤ ENNReal.ofReal (2 * Real.pi) := Q.halfPlane_closedCarrier_union_volume_le σ

end LowDimensionalTopology.Geometry.Hyperbolic

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian Mobius Surfaces

/-- Both original clauses hold for the unchanged original annular group,
its literal three boundary words, and every original Dirichlet center. -/
theorem annularPairBoundaryRecognition :
    ∀ (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
      (hin : 1 + r < x) (hout : x + r < E),
      let P := (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData
      let hNE := annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
      (∀ i : Fin 3, IsBoundaryHyperbolic P.asFuchsianDisc
        (annularDiscPeripheralWord E r x hE hr hin hout i)) ∧
      ∀ (w : P.domain.carrier), IsDirichletCenter P w →
        fuchsianNielsenCoreArea P hNE (dirichletDomain P w) ≤
          ENNReal.ofReal (2 * Real.pi) := by
  intro E r x hE hr hin hout
  exact ⟨annularDiscPeripheralWords_boundaryHyperbolic E r x hE hr hin hout,
    annularOriginalNielsenCoreArea_le_two_pi E r x hE hr hin hout⟩

section
open Fuchsian Mobius Surfaces
variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "P" => annularPairReflectionHalfPlaneData E r x hE hr hin hout
local notation "D" => HalfPlaneFuchsianGroup.cayleyData P
local notation "hNE" => annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
local notation "K" =>
  HalfPlaneFuchsianGroup.cayleyCoordinate P ⁻¹' fuchsianNielsenCore D hNE
local notation "S" => annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
local notation "A" => annularPeripheralMatrix E r x (zero_lt_one.trans hE) hr
local notation "g" => annularDiscPeripheralWord E r x hE hr hin hout

/-- Boundary recognition supplies the needed frontier feet. -/
theorem annularSixFeet_frontier_of_boundaryRecognition
    (K12 K23 K31 : HalfPlaneLine) (p12 p21 p23 p32 p31 p13 : ℍ)
    (h12 : (S 0).OrthogonalAt K12 p12) (h21 : (S 1).OrthogonalAt K12 p21)
    (h23 : (S 1).OrthogonalAt K23 p23) (h32 : (S 2).OrthogonalAt K23 p32)
    (h31 : (S 2).OrthogonalAt K31 p31) (h13 : (S 0).OrthogonalAt K31 p13) :
    p12 ∈ frontier K ∧ p21 ∈ frontier K ∧ p23 ∈ frontier K ∧
      p32 ∈ frontier K ∧ p31 ∈ frontier K ∧ p13 ∈ frontier K := by
  exact annularSixFeet_mem_originalNielsenLift_frontier E r x hE hr hin hout
    (annularPairBoundaryRecognition E r x hE hr hin hout).1 K12 K23 K31 p12 p21 p23 p32 p31 p13
    h12 h21 h23 h32 h31 h13

end

end LowDimensionalTopology.Geometry.Hyperbolic
