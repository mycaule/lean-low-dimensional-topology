/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalSeamLengths
public import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# The three full original cuff lengths determine the actual seam lengths

The same original peripheral matrices act as deck transformations of the
unchanged cover. The given original full-period cuffs therefore have their
literal complete BV lengths equal to those matrices' translation lengths.

The actual fixed seam lengths are then expressed by the right-hexagon arcosh
formula in these original BV cuff lengths. This also holds for every given
embedded path with the same actual seam image and endpoints, including
singular clocks. The exact fixed-set census remains on the original core.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval ENNReal
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian Surfaces Mobius

/-- The length of a perpendicular seam joining the cuffs of lengths `a,b`,
with opposite cuff length `c`, in the actual right-hexagon cosine rule. -/
def originalPantsSeamLength (a b c : ℝ) : ℝ :=
  Real.arcosh ((Real.cosh (c / 2) + Real.cosh (a / 2) * Real.cosh (b / 2)) /
    (Real.sinh (a / 2) * Real.sinh (b / 2)))

theorem originalPantsSeamLength_of_cosine_rule
    {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d)
    (hcos : Real.cosh d * Real.sinh (a / 2) * Real.sinh (b / 2) =
      Real.cosh (c / 2) + Real.cosh (a / 2) * Real.cosh (b / 2)) :
    d = originalPantsSeamLength a b c := by
  have hden : Real.sinh (a / 2) * Real.sinh (b / 2) ≠ 0 :=
    mul_ne_zero ((Real.sinh_pos_iff.mpr (half_pos ha)).ne')
      ((Real.sinh_pos_iff.mpr (half_pos hb)).ne')
  have he : Real.cosh d =
      (Real.cosh (c / 2) + Real.cosh (a / 2) * Real.cosh (b / 2)) /
        (Real.sinh (a / 2) * Real.sinh (b / 2)) :=
    (eq_div_iff hden).mpr (by simpa only [mul_assoc] using hcos)
  unfold originalPantsSeamLength
  rw [← he, Real.arcosh_cosh hd]

variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "P" => annularPairReflectionHalfPlaneData E r x hE hr hin hout
local notation "D" => HalfPlaneFuchsianGroup.cayleyData P
local notation "R" => threeBoundaryQuotientRiemannSurface D
local notation "M" => threeBoundaryQuotientModel D
  (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
local notation "J" => annularPairDiscQuotientReflection E r x hE hr hin hout
local notation "A" => annularPeripheralMatrix E r x (zero_lt_one.trans hE) hr
local notation "S" => annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
local notation "g" => annularDiscPeripheralWord E r x hE hr hin hout

/-- Each literal original peripheral matrix is a deck transformation of the
unchanged original half-plane cover. -/
theorem annularPeripheralMatrix_original_cover_invariant (i : Fin 3) (z : ℍ) :
    (M).halfPlaneCover (A i • z) = (M).halfPlaneCover z := by
  have hcoord (w : ℍ) : ((D).finiteCoordinate.symm (halfPlaneToDisc w)).val =
      cayleyMobius.val (halfPlaneBoundaryPoint w) := by
    have he := discFiniteHomeomorph_symm_coe (halfPlaneToDisc w)
    change _ = cayleyMobius.val (((w : ℂ) : ExtendedComplex))
    rw [cayleyMobius_apply, extendedCayley_halfPlane]
    exact he
  change mobiusDomainProjection (D).domain ((D).finiteCoordinate.symm
    (halfPlaneToDisc (A i • z))) =
      mobiusDomainProjection (D).domain ((D).finiteCoordinate.symm (halfPlaneToDisc z))
  apply Quotient.sound
  refine ⟨g i, Subtype.ext ?_⟩
  change (g i).val.val ((D).finiteCoordinate.symm (halfPlaneToDisc z)).val = _
  rw [hcoord, hcoord, ← annularPeripheralMatrix_disc E r x hE hr hin hout i]
  change (cayleyMobius * realSLMobius (A i) * cayleyMobius⁻¹) •
    (cayleyMobius • halfPlaneBoundaryPoint z) = cayleyMobius • halfPlaneBoundaryPoint (A i • z)
  have hz : halfPlaneBoundaryPoint (A i • z) =
      (realSLMobius (A i)) • halfPlaneBoundaryPoint z := (realSLMobius_action (A i) z).symm
  rw [hz]
  simp only [mul_smul, inv_smul_smul]

/-- The full original BV length of every given original cuff covered by the
specified actual word equals that same word's full translation length. -/
theorem annularOriginalCuff_length_of_covers
    (i : Fin 3) (q : OriginalClosedGeodesic M)
    (hcov : LiZhongQC.Covers (M).halfPlaneCover (A i) q.toLoop) :
    q.length = ENNReal.ofReal (hTranslationLength (hSLIsometry (A i))) ∧
      q.length.toReal = hTranslationLength (hSLIsometry (A i)) := by
  have hAH := annularPeripheralMatrix_hyperbolic E r x hE hr hin hout i
  have hA : realSLMobius (A i) ≠ 1 := hAH.1.1
  have ht := (realSLMobius_hyperbolic_iff (A i) hA).mp hAH
  let := (R).toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := (M).exists_halfPlaneCover_uniformization
  have hmem : A i ∈ Γ := (hΓ (A i)).2
    (annularPeripheralMatrix_original_cover_invariant E r x hE hr hin hout i)
  have hlen := q.length_eq_translationLength_of_covers hp (A i) hmem ht hcov
  refine ⟨hlen, ?_⟩
  rw [hlen, ENNReal.toReal_ofReal (hHyperbolic_translationLength_pos (A i) hA ht).le]

/-- The actual six-foot seam distances are determined by the literal full BV
lengths of the given original cuffs, with the original `(01,20,12)` word labels. -/
theorem annularSixFeet_original_seam_distances_of_cuff_lengths
    (q : Fin 3 → OriginalClosedGeodesic M)
    (hcov : ∀ i, LiZhongQC.Covers (M).halfPlaneCover (A i) (q i).toLoop)
    (K12 K23 K31 : HalfPlaneLine) (p12 p21 p23 p32 p31 p13 : ℍ)
    (h12 : (S 0).OrthogonalAt K12 p12) (h21 : (S 1).OrthogonalAt K12 p21)
    (h23 : (S 1).OrthogonalAt K23 p23) (h32 : (S 2).OrthogonalAt K23 p32)
    (h31 : (S 2).OrthogonalAt K31 p31) (h13 : (S 0).OrthogonalAt K31 p13) :
    dist p12 p13 = originalPantsSeamLength (q 0).length.toReal (q 1).length.toReal (q 2).length.toReal ∧
    dist p21 p23 = originalPantsSeamLength (q 0).length.toReal (q 2).length.toReal (q 1).length.toReal ∧
    dist p32 p31 = originalPantsSeamLength (q 1).length.toReal (q 2).length.toReal (q 0).length.toReal := by
  have hlen (i : Fin 3) := (annularOriginalCuff_length_of_covers E r x hE hr hin hout i (q i) (hcov i)).2
  have hcos := annularSixFeet_original_seam_cosine_rules E r x hE hr hin hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  dsimp only at hcos
  rw [← hlen 0, ← hlen 1, ← hlen 2] at hcos
  exact ⟨originalPantsSeamLength_of_cosine_rule (q 0).length_toReal_pos (q 1).length_toReal_pos
      dist_nonneg hcos.1,
    originalPantsSeamLength_of_cosine_rule (q 0).length_toReal_pos (q 2).length_toReal_pos
      dist_nonneg hcos.2.1,
    originalPantsSeamLength_of_cosine_rule (q 1).length_toReal_pos (q 2).length_toReal_pos
      dist_nonneg hcos.2.2⟩

/-- Every given embedded path along the same actual seam, including singular
original clocks, has this length determined by the three full original cuffs. -/
theorem annularSixFeet_original_seam_BV_length_of_cuffs
    (q : Fin 3 → OriginalClosedGeodesic M)
    (hcov : ∀ i, LiZhongQC.Covers (M).halfPlaneCover (A i) (q i).toLoop)
    (K12 K23 K31 : HalfPlaneLine) (p12 p21 p23 p32 p31 p13 : ℍ)
    (h12 : (S 0).OrthogonalAt K12 p12) (h21 : (S 1).OrthogonalAt K12 p21)
    (h23 : (S 1).OrthogonalAt K23 p23) (h32 : (S 2).OrthogonalAt K23 p32)
    (h31 : (S 2).OrthogonalAt K31 p31) (h13 : (S 0).OrthogonalAt K31 p13)
    (i : Fin 3)
    (p : Path ((M).halfPlaneCover (![p12, p21, p32] i))
      ((M).halfPlaneCover (![p13, p23, p31] i)))
    (hp : Function.Injective p)
    (htrace : range p = (M).halfPlaneCover ''
      closedHSegment (![p12, p21, p32] i) (![p13, p23, p31] i)) :
    ∃ hrect : (R).toRiemannAtlas.IsRectifiableCurve p.toContinuousMap,
      ((M).rectifiableCurveLength ⟨p.toContinuousMap, hrect⟩).toReal =
        (![originalPantsSeamLength (q 0).length.toReal (q 1).length.toReal (q 2).length.toReal,
          originalPantsSeamLength (q 0).length.toReal (q 2).length.toReal (q 1).length.toReal,
          originalPantsSeamLength (q 1).length.toReal (q 2).length.toReal (q 0).length.toReal] i) := by
  obtain ⟨hrect, hlength⟩ := annularSixFeet_original_seam_rectifiable_length E r x hE hr hin hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13 i p hp htrace
  have hd := annularSixFeet_original_seam_distances_of_cuff_lengths E r x hE hr hin hout q hcov
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  refine ⟨hrect, ?_⟩
  rw [hlength, ENNReal.toReal_ofReal dist_nonneg]
  fin_cases i
  · exact hd.1
  · exact hd.2.1
  · exact hd.2.2

/-- The exact fixed seams on the unchanged original core have measured BV
lengths determined by any given original full-period cuffs covering the same
three original words. No native-length or seam-length certificate is supplied. -/
theorem annularPair_original_fixed_seam_lengths_of_cuffs
    (q : Fin 3 → OriginalClosedGeodesic M)
    (hcov : ∀ i, LiZhongQC.Covers (M).halfPlaneCover (A i) (q i).toLoop) :
    ∃ u v : Fin 3 → ℍ,
      ∃ arc : (i : Fin 3) → Path ((M).halfPlaneCover (u i)) ((M).halfPlaneCover (v i)),
      ∃ hrect : ∀ i, (R).toRiemannAtlas.IsRectifiableCurve (arc i).toContinuousMap,
      (∀ i, u i ∈ (S i).carrier ∧ v i ∈ (S i).carrier ∧
        IsOriginalGeodesicArc M (arc i) ∧
        range (arc i) = (M).halfPlaneCover '' closedHSegment (u i) (v i) ∧
        (M).rectifiableCurveLength ⟨(arc i).toContinuousMap, hrect i⟩ =
          ENNReal.ofReal (dist (u i) (v i)) ∧
        ∀ t : I, J (arc i t) = arc i t) ∧
      Pairwise (fun i j => Disjoint (range (arc i)) (range (arc j))) ∧
      {z : MobiusDomainQuotient (D).domain | z ∈ threeBoundaryClosedCore D
        (annularPairReflectionDiscGroup_nonElementary E r x hE hr hin) ∧ J z = z} =
          ⋃ i : Fin 3, range (arc i) ∧
      ∀ i, ((M).rectifiableCurveLength ⟨(arc i).toContinuousMap, hrect i⟩).toReal =
        (![originalPantsSeamLength (q 0).length.toReal (q 1).length.toReal (q 2).length.toReal,
          originalPantsSeamLength (q 0).length.toReal (q 2).length.toReal (q 1).length.toReal,
          originalPantsSeamLength (q 1).length.toReal (q 2).length.toReal (q 0).length.toReal] i) := by
  obtain ⟨u, v, arc, hrect, hgeom, hdisj, hfixed, hcos⟩ :=
    annularPair_original_fixed_seams_BV_lengths E r x hE hr hin hout
  have hlen (i : Fin 3) := (annularOriginalCuff_length_of_covers E r x hE hr hin hout i (q i) (hcov i)).2
  let d : Fin 3 → ℝ := fun i =>
    ((M).rectifiableCurveLength ⟨(arc i).toContinuousMap, hrect i⟩).toReal
  dsimp only at hcos
  rw [← hlen 0, ← hlen 1, ← hlen 2] at hcos
  have hd₀ : d 0 = originalPantsSeamLength (q 0).length.toReal (q 1).length.toReal (q 2).length.toReal :=
    originalPantsSeamLength_of_cosine_rule (q 0).length_toReal_pos (q 1).length_toReal_pos
      ENNReal.toReal_nonneg hcos.1
  have hd₁ : d 1 = originalPantsSeamLength (q 0).length.toReal (q 2).length.toReal (q 1).length.toReal :=
    originalPantsSeamLength_of_cosine_rule (q 0).length_toReal_pos (q 2).length_toReal_pos
      ENNReal.toReal_nonneg hcos.2.1
  have hd₂ : d 2 = originalPantsSeamLength (q 1).length.toReal (q 2).length.toReal (q 0).length.toReal :=
    originalPantsSeamLength_of_cosine_rule (q 1).length_toReal_pos (q 2).length_toReal_pos
      ENNReal.toReal_nonneg hcos.2.2
  refine ⟨u, v, arc, hrect, hgeom, hdisj, hfixed, ?_⟩
  intro i
  fin_cases i
  · exact hd₀
  · exact hd₁
  · exact hd₂

end LowDimensionalTopology.Geometry.Hyperbolic
