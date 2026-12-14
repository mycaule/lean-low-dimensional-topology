/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalHexagonCore
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularShortestSeamMirrorSides
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularMirrorChamberSigns
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.NativeShortestBoundaryPairs

/-! The actual three cuff images are disjoint and individually reflection
invariant. A genuine shortest native pair whose source is in the original
chamber has target on the corresponding real cuff axis; common-perpendicular
uniqueness then puts its source on a real original reflection mirror. -/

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

/-- The three actual cuff axes project to the three distinct original
frontier components, hence their complete projected images are disjoint. -/
theorem annularSixFeet_original_cuff_axis_images_pairwise_disjoint
    (h12 : (S 0).OrthogonalAt K12 p12) (h21 : (S 1).OrthogonalAt K12 p21)
    (h23 : (S 1).OrthogonalAt K23 p23) (h32 : (S 2).OrthogonalAt K23 p32)
    (h31 : (S 2).OrthogonalAt K31 p31) (h13 : (S 0).OrthogonalAt K31 p13) :
    Pairwise (fun i j : Fin 3 => Disjoint (B i) (B j)) := by
  obtain ⟨q, _hq, hinj, hall, ht0, ht1, ht2, _hfeet⟩ :=
    annularSixFeet_original_cuff_endpoints E r x hE hr hin hout
      (annularDiscPeripheralWords_boundaryHyperbolic E r x hE hr hin hout)
      (annularPair_originalNielsenSignature E r x hE hr hin hout)
      K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  have htrace (i : Fin 3) : range (q i).curve = B i := by
    fin_cases i
    · exact ht0
    · exact ht1
    · exact ht2
  intro i j hij
  rw [← htrace i, ← htrace j]
  exact annularOriginalCuffRanges_pairwise_disjoint E r x hE hr hin hout q hinj hall hij

/-- The same original quotient reflection preserves each of those actual
whole cuff images, with its original raw-word label. -/
theorem annularSixFeet_reflection_preserves_cuff_axis_image
    (h12 : (S 0).OrthogonalAt K12 p12) (h23 : (S 1).OrthogonalAt K23 p23)
    (h13 : (S 0).OrthogonalAt K31 p13) (i : Fin 3) :
    J '' B i = B i := by
  fin_cases i
  · exact annularOriginalMirror_perpendicular_trace_invariant E r x hE hr hin hout 0 K12 p12 h12
  · exact annularOriginalMirror_perpendicular_trace_invariant E r x hE hr hin hout 0 K31 p13 h13
  · exact annularOriginalMirror_perpendicular_trace_invariant E r x hE hr hin hout 1 K23 p23 h23

/-- A genuinely shortest native pair between the complete original cuff
preimages, whose source point lies in the actual chamber, starts at a fixed
point of the original quotient reflection. All chamber frontier geometry
comes from the unchanged original six-foot Nielsen core. -/
theorem annularSixFeet_shortest_pair_fixed_of_source_mem_chamber
    (h12 : (S 0).OrthogonalAt K12 p12) (h21 : (S 1).OrthogonalAt K12 p21)
    (h23 : (S 1).OrthogonalAt K23 p23) (h32 : (S 2).OrthogonalAt K23 p32)
    (h31 : (S 2).OrthogonalAt K31 p31) (h13 : (S 0).OrthogonalAt K31 p13)
    (Q : RightHexagon) (hvertex : Q.vertex = ![p12, p21, p23, p32, p31, p13])
    (hside : Q.side = ![K12, S 1, K23, S 2, K31, S 0])
    (i j : Fin 3) (hij : i ≠ j) (u v : ℍ)
    (hu : u ∈ (L i).carrier) (hv : (M).halfPlaneCover v ∈ B j)
    (hvF : v ∈ frontier K) (huC : u ∈ annularClosedMirrorChamber E r x)
    (hmin : ∀ a ∈ (M).halfPlaneCover ⁻¹' B i,
      ∀ b ∈ (M).halfPlaneCover ⁻¹' B j, dist u v ≤ dist a b) :
    J ((M).halfPlaneCover u) = (M).halfPlaneCover u := by
  classical
  by_cases hfix : ∃ k : Fin 3, u ∈ (S k).carrier
  · obtain ⟨k, hk⟩ := hfix
    rw [annularPairDiscQuotientReflection_halfPlaneCover_mirror E r x hE hr hin hout k,
      ((S k).reflection_fixed_iff u).mpr hk]
  push Not at hfix
  have hB := annularSixFeet_reflection_preserves_cuff_axis_image E r x hE hr hin hout
    K12 K23 K31 p12 p23 p13 h12 h23 h13 j
  have hprod (k : Fin 3) : 0 ≤ (S k).normalTimeAt u * (S k).normalTimeAt v := by
    apply native_shortest_pair_normal_mul_nonneg
      ((M).halfPlaneCover ⁻¹' B i) ((M).halfPlaneCover ⁻¹' B j) u v
      (mem_image_of_mem (M).halfPlaneCover hu) hv hmin (S k)
    rintro _ ⟨b, hb, rfl⟩
    change (M).halfPlaneCover ((S k).reflection b) ∈ B j
    rw [← annularPairDiscQuotientReflection_halfPlaneCover_mirror E r x hE hr hin hout]
    exact hB ▸ mem_image_of_mem J hb
  have hvC := annularClosedMirrorChamber_mem_of_normal_products E r x hE hr u v huC hfix hprod
  have hvAxes := annularSixFeet_originalFrontier_chamber_mem_cuff_axis E r x hE hr hin hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13 Q hvertex hside v hvF hvC
  have hdisj := annularSixFeet_original_cuff_axis_images_pairwise_disjoint E r x hE hr hin hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  have hvL : v ∈ (L j).carrier := by
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, v ∈ (L k).carrier := by
      rcases hvAxes with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨2, h⟩
      · exact ⟨1, h⟩
    have hkj : k = j := by
      by_contra hn
      exact disjoint_left.mp (hdisj hn) (mem_image_of_mem (M).halfPlaneCover hk) hv
    simpa only [hkj] using hk
  have huv : u ≠ v := by
    rintro rfl
    exact disjoint_left.mp (hdisj hij) (mem_image_of_mem (M).halfPlaneCover hu) hv
  obtain ⟨N, huN, hvN⟩ := (L i).exists_common_perpendicular_of_minimizing_endpoints
    (L j) u v hu hvL huv (fun a ha b hb => hmin a (mem_image_of_mem (M).halfPlaneCover ha)
      b (mem_image_of_mem (M).halfPlaneCover hb))
  have hinj : Function.Injective (![p12, p21, p23, p32, p31, p13] : Fin 6 → ℍ) :=
    hvertex ▸ Q.vertex_injective
  have hperp (S' L' K' : HalfPlaneLine) (a b : ℍ) (hab : a ≠ b)
      (ha : S'.OrthogonalAt L' a) (hb : S'.OrthogonalAt K' b)
      (huN : L'.OrthogonalAt N u) (hvN : K'.OrthogonalAt N v) : u ∈ S'.carrier := by
    have he := S'.common_perpendicular_feet_eq L' K' N a b u v hab ha hb huN hvN
    exact he.1.symm ▸ ha.1
  have hmirror : ∃ k : Fin 3, u ∈ (S k).carrier := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact ⟨0, hperp (S 0) K12 K31 p12 p13 (hinj.ne (by decide : (0 : Fin 6) ≠ 5)) h12 h13 huN hvN⟩
    · exact ⟨1, hperp (S 1) K12 K23 p21 p23 (hinj.ne (by decide : (1 : Fin 6) ≠ 2)) h21 h23 huN hvN⟩
    · exact ⟨0, hperp (S 0) K31 K12 p13 p12 (hinj.ne (by decide : (5 : Fin 6) ≠ 0)) h13 h12 huN hvN⟩
    · exact (hij rfl).elim
    · exact ⟨2, hperp (S 2) K31 K23 p31 p32 (hinj.ne (by decide : (4 : Fin 6) ≠ 3)) h31 h32 huN hvN⟩
    · exact ⟨1, hperp (S 1) K23 K12 p23 p21 (hinj.ne (by decide : (2 : Fin 6) ≠ 1)) h23 h21 huN hvN⟩
    · exact ⟨2, hperp (S 2) K23 K31 p32 p31 (hinj.ne (by decide : (3 : Fin 6) ≠ 4)) h32 h31 huN hvN⟩
    · exact (hij rfl).elim
  obtain ⟨k, hk⟩ := hmirror
  exact (hfix k hk).elim

end LowDimensionalTopology.Geometry.Hyperbolic
