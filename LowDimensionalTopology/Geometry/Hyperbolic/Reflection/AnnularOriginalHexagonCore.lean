/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalCoreArea
public import LowDimensionalTopology.Geometry.Polygon.Convexity.FiniteHullSupports
public import LowDimensionalTopology.Geometry.Hyperbolic.Area.FiniteAreaIdealBoundary
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalClosedSlices

/-! The real six-foot hexagon lies in the original closed convex Nielsen
lift. Strict supported points lie in its original open core; the exact open
and closed mirror clips then identify every chamber frontier point with one
of the three real cuff axes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Polygon
open Hyperbolic

/-- The genuine closed hexagon lies in every actual hyperbolically convex
set containing its six original vertices. -/
theorem RightHexagon.halfPlane_closedCarrier_subset_of_vertices
    (Q : RightHexagon) {T : Set ℍ} (hT : HConvex T)
    (hv : ∀ i : Fin 6, Q.vertex i ∈ T) :
    {z : ℍ | discToClosedModel (halfPlaneToDisc z) ∈ Q.toDiscPolygon.closedCarrier} ⊆ T := by
  let k : ℍ → ℂ := halfPlaneKleinCoordinate
  have hconv : Convex ℝ (k '' T) := by
    have h := (discHConvex_iff_klein_convex _).mp
      ((hConvex_iff_cayley_discHConvex T).mp hT)
    rw [image_image] at h
    exact h
  have hsub : range (fun i : Fin 6 => closedKleinCoordinate (Q.polygonSupportData.vertices i)) ⊆ k '' T := by
    rintro _ ⟨i, rfl⟩
    refine ⟨Q.vertex i, hv i, ?_⟩
    exact (closedKleinCoordinate_disc_inclusion (halfPlaneToDisc (Q.vertex i))).symm
  intro z hz
  have hreg : k z ∈ Q.polygonSupportData.toCenteredData.kleinRegion := by
    rw [← Q.polygonSupportData.toCenteredData.closedModelClosure_image]
    refine ⟨discToClosedModel (halfPlaneToDisc z), hz, ?_⟩
    exact closedKleinCoordinate_disc_inclusion (halfPlaneToDisc z)
  rw [cyclic_support_region_eq_convexHull] at hreg
  obtain ⟨w, hw, he⟩ := convexHull_min hsub hconv hreg
  exact isOpenEmbedding_halfPlaneKleinCoordinate.injective he ▸ hw

/-- Every strictly supported point lies in any nonempty open convex region
whose closure contains the actual six vertices. -/
theorem RightHexagon.strict_side_normals_mem_of_vertices_mem_closure
    (Q : RightHexagon) {T : Set ℍ} (hT : HConvex T) (hoT : IsOpen T) (hnT : T.Nonempty)
    (hv : ∀ i : Fin 6, Q.vertex i ∈ closure T) (z : ℍ)
    (hz : ∀ i : Fin 6, 0 < (Q.side i).normalTimeAt z *
      (Q.side i).normalTimeAt (Q.vertex (i + 2))) : z ∈ T := by
  let U : Set ℍ := {w | ∀ i : Fin 6, 0 < (Q.side i).normalTimeAt w *
    (Q.side i).normalTimeAt (Q.vertex (i + 2))}
  have hoU : IsOpen U := by
    have he : U = ⋂ i : Fin 6, {w | 0 < (Q.side i).normalTimeAt w *
        (Q.side i).normalTimeAt (Q.vertex (i + 2))} := by ext w; simp [U]
    rw [he]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const
      ((Q.side i).normalTimeAt_continuous.mul continuous_const))
  have hsub : U ⊆ closure T := by
    intro w hw
    apply Q.halfPlane_closedCarrier_subset_of_vertices hT.closure hv
    exact Q.mem_closedCarrier_of_side_normals w (fun i => (hw i).le)
  have hreg : interior (closure T) = T := by
    apply cayleyHomeomorph.injective.image_injective
    rw [cayleyHomeomorph.image_interior, cayleyHomeomorph.image_closure]
    exact ((hConvex_iff_cayley_discHConvex T).mp hT).interior_closure_eq_of_isOpen
      (cayleyHomeomorph.isOpenMap T hoT) (hnT.image halfPlaneToDisc)
  rw [← hreg]
  exact interior_maximal hsub hoU hz

end LowDimensionalTopology.Geometry.Polygon
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian LowDimensionalTopology.Geometry.Polygon
variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "P" => annularPairReflectionHalfPlaneData E r x hE hr hin hout
local notation "D" => HalfPlaneFuchsianGroup.cayleyData P
local notation "hNE" => annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
local notation "K" => HalfPlaneFuchsianGroup.cayleyCoordinate P ⁻¹' fuchsianNielsenCore D hNE
local notation "S" => annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr

/-- A genuine frontier point of the original closed core in its original
chamber lies on an actual side of the same six-foot hexagon. -/
theorem annularSixFeet_originalFrontier_chamber_mem_side
    (K12 K23 K31 : HalfPlaneLine) (p12 p21 p23 p32 p31 p13 : ℍ)
    (h12 : (S 0).OrthogonalAt K12 p12) (h21 : (S 1).OrthogonalAt K12 p21)
    (h23 : (S 1).OrthogonalAt K23 p23) (h32 : (S 2).OrthogonalAt K23 p32)
    (h31 : (S 2).OrthogonalAt K31 p31) (h13 : (S 0).OrthogonalAt K31 p13)
    (Q : RightHexagon) (hvertex : Q.vertex = ![p12, p21, p23, p32, p31, p13])
    (hside : Q.side = ![K12, S 1, K23, S 2, K31, S 0])
    (z : ℍ) (hzK : z ∈ frontier K) (hzC : z ∈ annularClosedMirrorChamber E r x) :
    ∃ i : Fin 6, z ∈ (Q.side i).carrier := by
  obtain ⟨hoK, hnK, hcK⟩ := annularPairOriginalNielsenLift_properties E r x hE hr hin hout
  obtain ⟨hf12, hf23, hf31⟩ := annularSixFeet_axes_originalNielsen_frontier E r x hE hr hin hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  have hv : ∀ i : Fin 6, Q.vertex i ∈ closure K := by
    intro i
    rw [hvertex]
    fin_cases i
    · exact frontier_subset_closure (hf12 h12.2.1)
    · exact frontier_subset_closure (hf12 h21.2.1)
    · exact frontier_subset_closure (hf23 h23.2.1)
    · exact frontier_subset_closure (hf23 h32.2.1)
    · exact frontier_subset_closure (hf31 h31.2.1)
    · exact frontier_subset_closure (hf31 h13.2.1)
  have hnonneg (i : Fin 6) : 0 ≤ (Q.side i).normalTimeAt z *
      (Q.side i).normalTimeAt (Q.vertex (i + 2)) := by
    by_cases hi : i = 0 ∨ i = 2 ∨ i = 4
    · have hs : K ⊆ {w : ℍ | 0 ≤ (Q.side i).normalTimeAt w *
          (Q.side i).normalTimeAt (Q.vertex (i + 2))} := by
        intro w hw
        exact (annularSixFeet_originalNielsen_even_side_normal_pos E r x hE hr hin hout
          K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13 Q hvertex hside i hi w hw).le
      exact closure_minimal hs
        (isClosed_le continuous_const ((Q.side i).normalTimeAt_continuous.mul continuous_const))
        (frontier_subset_closure hzK)
    · exact annularSixFeet_chamber_odd_side_normal_nonneg E r x hE hr hin hout
        K12 K23 K31 p12 p21 p23 p32 p31 p13 h21 h32 h13 Q hvertex hside i
        (by fin_cases i <;> simp_all) z hzC
  by_contra hn
  push Not at hn
  have hpos (i : Fin 6) : 0 < (Q.side i).normalTimeAt z *
      (Q.side i).normalTimeAt (Q.vertex (i + 2)) :=
    lt_of_le_of_ne (hnonneg i) (Ne.symm (mul_ne_zero
      (fun he => hn i (((Q.side i).normalTimeAt_eq_zero_iff z).mp he))
      (Q.polygonSeed_time_ne_zero i)))
  have hzIn := Q.strict_side_normals_mem_of_vertices_mem_closure hcK hoK hnK hv z hpos
  rw [hoK.frontier_eq] at hzK
  exact hzK.2 hzIn


/-- In its original closed mirror chamber, the actual core frontier lies
on the three genuine cuff axes. On mirror edges the exact open/closed
Nielsen clips leave only the actual six feet, already on those same axes. -/
theorem annularSixFeet_originalFrontier_chamber_mem_cuff_axis
    (K12 K23 K31 : HalfPlaneLine) (p12 p21 p23 p32 p31 p13 : ℍ)
    (h12 : (S 0).OrthogonalAt K12 p12) (h21 : (S 1).OrthogonalAt K12 p21)
    (h23 : (S 1).OrthogonalAt K23 p23) (h32 : (S 2).OrthogonalAt K23 p32)
    (h31 : (S 2).OrthogonalAt K31 p31) (h13 : (S 0).OrthogonalAt K31 p13)
    (Q : RightHexagon) (hvertex : Q.vertex = ![p12, p21, p23, p32, p31, p13])
    (hside : Q.side = ![K12, S 1, K23, S 2, K31, S 0])
    (z : ℍ) (hzK : z ∈ frontier K) (hzC : z ∈ annularClosedMirrorChamber E r x) :
    z ∈ K12.carrier ∨ z ∈ K23.carrier ∨ z ∈ K31.carrier := by
  have hoK := (annularPairOriginalNielsenLift_properties E r x hE hr hin hout).1
  have hzcl : z ∈ closure K := frontier_subset_closure hzK
  have hznot : z ∉ K := by
    rw [hoK.frontier_eq] at hzK
    exact hzK.2
  obtain ⟨hc0, hc1, hc2⟩ := annularSixFeet_originalNielsenLift_closed_mirror_clips
    E r x hE hr hin hout
    (annularDiscPeripheralWords_boundaryHyperbolic E r x hE hr hin hout)
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  obtain ⟨ho0, ho1, ho2⟩ := annularSixFeet_originalNielsen_mirror_clips
    E r x hE hr hin hout K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  have hends (L : HalfPlaneLine) (a b : ℍ) (hab : a ≠ b)
      (hc : closure K ∩ L.carrier = closedHSegment a b)
      (ho : K ∩ L.carrier = openHSegment a b) (hzL : z ∈ L.carrier) : z = a ∨ z = b := by
    by_contra hn
    push Not at hn
    have hclosed : z ∈ closedHSegment a b := hc ▸ ⟨hzcl, hzL⟩
    have hopen : z ∈ openHSegment a b := (mem_openHSegment_iff hab).mpr ⟨hclosed, hn.1, hn.2⟩
    exact hznot ((ho.symm ▸ hopen).1)
  have hx : 0 < x := (add_pos zero_lt_one hr).trans hin
  obtain ⟨hne0, hne1, hne2⟩ := annular_common_perpendicular_feet_ne
    E r x (zero_lt_one.trans hE) hr hE hx K12 K23 K31 p12 p21 p23 p32 p31 p13
    h12 h21 h23 h32 h31 h13
  obtain ⟨i, hi⟩ := annularSixFeet_originalFrontier_chamber_mem_side E r x hE hr hin hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13 Q hvertex hside z hzK hzC
  rw [hside] at hi
  fin_cases i
  · exact Or.inl hi
  · rcases hends (S 1) p21 p23 hne1 hc1 ho1 hi with rfl | rfl
    · exact Or.inl h21.2.1
    · exact Or.inr (Or.inl h23.2.1)
  · exact Or.inr (Or.inl hi)
  · rcases hends (S 2) p32 p31 hne2.symm hc2 ho2 hi with rfl | rfl
    · exact Or.inr (Or.inl h32.2.1)
    · exact Or.inr (Or.inr h31.2.1)
  · exact Or.inr (Or.inr hi)
  · rcases hends (S 0) p12 p13 hne0 hc0 ho0 hi with rfl | rfl
    · exact Or.inl h12.2.1
    · exact Or.inr (Or.inr h13.2.1)

end LowDimensionalTopology.Geometry.Hyperbolic
