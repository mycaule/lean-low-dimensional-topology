/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularShortestPairLabeledFeet
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularCuffReflectionFixedPoints

/-! The original all-rectifiable minimum of a given seam determines its
actual endpoints as the six feet prescribed by its ordered cuff labels.
The actual source lift is produced from the proved two-fixed-foot census;
the given path and its complete rectifiable clock remain unchanged. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian Surfaces LowDimensionalTopology.Geometry.Polygon
variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "P" => annularPairReflectionHalfPlaneData E r x hE hr hin hout
local notation "D" => HalfPlaneFuchsianGroup.cayleyData P
local notation "hNE" => annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
local notation "M" => threeBoundaryQuotientModel D
  (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
local notation "C" => threeBoundaryOpenCore D hNE
local notation "K" => HalfPlaneFuchsianGroup.cayleyCoordinate P ⁻¹' fuchsianNielsenCore D hNE
local notation "S" => annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
local notation "J" => annularPairDiscQuotientReflection E r x hE hr hin hout
local notation "A" => annularPeripheralMatrix E r x (zero_lt_one.trans hE) hr
variable (K12 K23 K31 : HalfPlaneLine) (p12 p21 p23 p32 p31 p13 : ℍ)
local notation "L" => (![K12, K31, K23] : Fin 3 → HalfPlaneLine)
local notation "B" => (fun i : Fin 3 => HyperbolicSurfaceModel.halfPlaneCover M '' HalfPlaneLine.carrier (L i))
local notation "F" => (![![p12, p12, p21], ![p13, p13, p31], ![p23, p32, p23]] : Fin 3 → Fin 3 → ℍ)

/-- On each actual cuff, the two reflection-fixed points are the two
specific projected adjacent-mirror feet of the original six-foot data. -/
theorem annularSixFeet_original_fixed_point_on_cuff_iff
    (h12 : (S 0).OrthogonalAt K12 p12) (h21 : (S 1).OrthogonalAt K12 p21)
    (h23 : (S 1).OrthogonalAt K23 p23) (h32 : (S 2).OrthogonalAt K23 p32)
    (h31 : (S 2).OrthogonalAt K31 p31) (h13 : (S 0).OrthogonalAt K31 p13)
    (i : Fin 3) (y : MobiusDomainQuotient (D).domain) (hy : y ∈ B i) :
    J y = y ↔ y = (M).halfPlaneCover (![p21, p13, p32] i) ∨
      y = (M).halfPlaneCover (![p12, p31, p23] i) := by
  obtain ⟨q, hq, hcov, _hlen, _hinj, _hall, c₀, c₁, hfeet, _hclock, hphase⟩ :=
    annularSixFeet_original_reflection_phases E r x hE hr hin hout
      K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  have hN (k : Fin 3) : (A k • · : ℍ → ℍ) '' (L k).carrier = (L k).carrier := by
    fin_cases k
    · change (reflectionProductSL (S 0) (S 1) • · : ℍ → ℍ) '' K12.carrier = K12.carrier
      exact reflectionProductSL_preserves_perpendicular (S 0) (S 1) K12 p12 p21 h12 h21
    · change (reflectionProductSL (S 2) (S 0) • · : ℍ → ℍ) '' K31.carrier = K31.carrier
      exact reflectionProductSL_preserves_perpendicular (S 2) (S 0) K31 p31 p13 h31 h13
    · change (reflectionProductSL (S 1) (S 2) • · : ℍ → ℍ) '' K23.carrier = K23.carrier
      exact reflectionProductSL_preserves_perpendicular (S 1) (S 2) K23 p23 p32 h23 h32
  have htrace : range (q i).curve = B i := annularPeripheralInvariantLine_original_trace
    E r x hE hr hin hout (annularDiscPeripheralWords_boundaryHyperbolic E r x hE hr hin hout)
      i (q i) (hcov i) (L i) (hN i)
  let c : range (q i).curve := ⟨y, by rw [htrace]; exact hy⟩
  obtain ⟨hc₀, hc₁, hfix₀, hfix₁, _hne, _hdisp, hhalf⟩ := hfeet i
  obtain ⟨hJcuff, hφ⟩ := hphase i
  have hf := originalCuffReflection_fixed_iff_two_half_period_feet
    (q i) (hq i) J hJcuff hφ (c₀ i) (c₁ i) hfix₀ hfix₁ hhalf c
  constructor
  · intro h
    rcases hf.mp h with he | he
    · exact Or.inl ((congrArg Subtype.val he).trans hc₀)
    · exact Or.inr ((congrArg Subtype.val he).trans hc₁)
  · rintro (he | he)
    · have hyc : y = (c₀ i).val := he.trans hc₀.symm
      rw [hyc]
      exact hfix₀
    · have hyc : y = (c₁ i).val := he.trans hc₁.symm
      rw [hyc]
      exact hfix₁

/-- Every given original ALL-rectifiable shortest seam has the exact two
projected six-foot endpoints prescribed by its ordered pair of cuff labels.
The given curve is retained; a genuine lift is chosen only to prove its
actual endpoint values. No canonical-lift or shortestness certificate is
added. -/
theorem annularSixFeet_original_shortest_seam_labeled_endpoints
    (h12 : (S 0).OrthogonalAt K12 p12) (h21 : (S 1).OrthogonalAt K12 p21)
    (h23 : (S 1).OrthogonalAt K23 p23) (h32 : (S 2).OrthogonalAt K23 p32)
    (h31 : (S 2).OrthogonalAt K31 p31) (h13 : (S 0).OrthogonalAt K31 p13)
    (Q : RightHexagon) (hvertex : Q.vertex = ![p12, p21, p23, p32, p31, p13])
    (hside : Q.side = ![K12, S 1, K23, S 2, K31, S 0])
    (i j : Fin 3) (hij : i ≠ j)
    (p : RiemannSurfaceRectifiableCurvePiece (threeBoundaryQuotientRiemannSurface D))
    (hpi : p.curve 0 ∈ B i) (hpj : p.curve 1 ∈ B j)
    (hmin : ∀ d : RiemannSurfaceRectifiableCurvePiece (threeBoundaryQuotientRiemannSurface D),
      range d.curve ⊆ closure C → d.curve 0 ∈ B i → d.curve 1 ∈ B j →
        (M).rectifiableCurveLength p ≤ (M).rectifiableCurveLength d) :
    p.curve 0 = (M).halfPlaneCover (F i j) ∧ p.curve 1 = (M).halfPlaneCover (F j i) := by
  have hfix := (annularSixFeet_original_shortest_seam_endpoints_fixed E r x hE hr hin hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13 Q hvertex hside
      i j hij p hpi hpj hmin).1
  have hs := (annularSixFeet_original_fixed_point_on_cuff_iff E r x hE hr hin hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13 i (p.curve 0) hpi).mp hfix
  obtain ⟨u, l, hup, huL, huS⟩ : ∃ (u : ℍ) (l : Fin 3),
      (M).halfPlaneCover u = p.curve 0 ∧ u ∈ (L i).carrier ∧ u ∈ (S l).carrier := by
    fin_cases i
    · rcases hs with he | he
      · exact ⟨p21, 1, he.symm, h21.2.1, h21.1⟩
      · exact ⟨p12, 0, he.symm, h12.2.1, h12.1⟩
    · rcases hs with he | he
      · exact ⟨p13, 0, he.symm, h13.2.1, h13.1⟩
      · exact ⟨p31, 2, he.symm, h31.2.1, h31.1⟩
    · rcases hs with he | he
      · exact ⟨p32, 2, he.symm, h32.2.1, h32.1⟩
      · exact ⟨p23, 1, he.symm, h23.2.1, h23.1⟩
  let f := (M).halfPlaneCover_covering.liftPath p.curve u hup.symm
  have hf (t : I) : (M).halfPlaneCover (f t) = p.curve t :=
    congrFun ((M).halfPlaneCover_covering.liftPath_lifts p.curve u hup.symm) t
  have hf₀ : f 0 = u := (M).halfPlaneCover_covering.liftPath_zero _ _ _
  obtain ⟨hpre, hconvex⟩ := annularOriginal_closedCore_preimage_convex E r x hE hr hin hout
  obtain ⟨_hfront, hBF⟩ := annularSixFeet_original_cuff_images_subset_frontier E r x hE hr hin hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  have hlegal (k : Fin 3) (a : ℍ) (ha : (M).halfPlaneCover a ∈ B k) : a ∈ closure K := by
    rw [← hpre]
    exact frontier_subset_closure (hBF k ha)
  have hnative : ∀ a ∈ (M).halfPlaneCover ⁻¹' B i,
      ∀ b ∈ (M).halfPlaneCover ⁻¹' B j, dist u (f 1) ≤ dist a b := by
    intro a ha b hb
    have h := shortest_original_seam_native_dist_le M C (B i) (B j) (closure K) hpre hconvex
      p hmin f hf a b (hlegal i a ha) (hlegal j b hb) ha hb
    rwa [hf₀] at h
  have h := annularSixFeet_native_shortest_pair_endpoints_of_source_mem_mirror E r x hE hr hin hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13 Q hvertex hside
      i j hij u (f 1) huL (by rw [hf]; exact hpj) l huS hnative
  exact ⟨hup.symm.trans h.1, (hf 1).symm.trans h.2⟩

end LowDimensionalTopology.Geometry.Hyperbolic
