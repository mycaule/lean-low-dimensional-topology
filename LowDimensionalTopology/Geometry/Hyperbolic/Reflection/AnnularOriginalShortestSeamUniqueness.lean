/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalShortestSeamLabeledFeet
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalShortestSeamFeet

/-! Two given original globally shortest seams between the same distinct
actual cuffs have identical ordered endpoints. All six-foot and chamber
data are produced from the original strict parameters; no canonical lift,
regular parameterization, or whole-curve equality is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian Surfaces
variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "P" => annularPairReflectionHalfPlaneData E r x hE hr hin hout
local notation "D" => HalfPlaneFuchsianGroup.cayleyData P
local notation "hNE" => annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
local notation "M" => threeBoundaryQuotientModel D
  (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
local notation "C" => threeBoundaryOpenCore D hNE

/-- Any two given original globally shortest seams between the same two
distinct actual cuffs have the same actual start and end points. All native
lifts, six feet, labels and chamber conditions are supplied internally; the
two original curves and their arbitrary rectifiable clocks are retained. -/
theorem annularOriginal_shortest_seam_endpoints_unique
    (A B : Set (MobiusDomainQuotient (D).domain))
    (hA : ∃ a ∈ frontier C, connectedComponentIn (frontier C) a = A)
    (hB : ∃ b ∈ frontier C, connectedComponentIn (frontier C) b = B) (hAB : A ≠ B)
    (p d : RiemannSurfaceRectifiableCurvePiece (threeBoundaryQuotientRiemannSurface D))
    (hpA : p.curve 0 ∈ A) (hpB : p.curve 1 ∈ B)
    (hdA : d.curve 0 ∈ A) (hdB : d.curve 1 ∈ B)
    (hminp : ∀ q : RiemannSurfaceRectifiableCurvePiece (threeBoundaryQuotientRiemannSurface D),
      range q.curve ⊆ closure C → q.curve 0 ∈ A → q.curve 1 ∈ B →
        (M).rectifiableCurveLength p ≤ (M).rectifiableCurveLength q)
    (hmind : ∀ q : RiemannSurfaceRectifiableCurvePiece (threeBoundaryQuotientRiemannSurface D),
      range q.curve ⊆ closure C → q.curve 0 ∈ A → q.curve 1 ∈ B →
        (M).rectifiableCurveLength d ≤ (M).rectifiableCurveLength q) :
    p.curve 0 = d.curve 0 ∧ p.curve 1 = d.curve 1 := by
  obtain ⟨K12, K23, K31, p12, p21, p23, p32, p31, p13, h12, h21, h23, h32, h31, h13⟩ :=
    annularPairReflectionMirrors_exists_sixFeet E r x hE hr hin hout
  obtain ⟨Q, hvertex, hside, _harea⟩ := annularSixFeet_exists_rightHexagon_area E r x hE hr hin hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  obtain ⟨q, _hq, _hinj, hall, ht0, ht1, ht2, _hfeet⟩ :=
    annularSixFeet_original_cuff_endpoints E r x hE hr hin hout
      (annularDiscPeripheralWords_boundaryHyperbolic E r x hE hr hin hout)
      (annularPair_originalNielsenSignature E r x hE hr hin hout)
      K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  obtain ⟨i, hi⟩ : A ∈ range (fun i => range (q i).curve) := by rw [hall]; exact hA
  obtain ⟨j, hj⟩ : B ∈ range (fun j => range (q j).curve) := by rw [hall]; exact hB
  have hij : i ≠ j := by rintro rfl; exact hAB (hi.symm.trans hj)
  let L : Fin 3 → HalfPlaneLine := ![K12, K31, K23]
  have htrace (k : Fin 3) : range (q k).curve = (M).halfPlaneCover '' (L k).carrier := by
    fin_cases k
    · exact ht0
    · exact ht1
    · exact ht2
  have hAi : A = (M).halfPlaneCover '' (L i).carrier := hi.symm.trans (htrace i)
  have hBj : B = (M).halfPlaneCover '' (L j).carrier := hj.symm.trans (htrace j)
  rw [hAi] at hpA hdA hminp hmind
  rw [hBj] at hpB hdB hminp hmind
  have hp := annularSixFeet_original_shortest_seam_labeled_endpoints E r x hE hr hin hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13 Q hvertex hside
      i j hij p hpA hpB hminp
  have hd := annularSixFeet_original_shortest_seam_labeled_endpoints E r x hE hr hin hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13 Q hvertex hside
      i j hij d hdA hdB hmind
  exact ⟨hp.1.trans hd.1.symm, hp.2.trans hd.2.symm⟩

/-- The exact C1 length-minimum field of the original FN record suffices
for equality of the two actual ordered feet, without changing either curve. -/
theorem annularOriginal_shortest_c1_seam_endpoints_unique
    (A B : Set (MobiusDomainQuotient (D).domain))
    (hA : ∃ a ∈ frontier C, connectedComponentIn (frontier C) a = A)
    (hB : ∃ b ∈ frontier C, connectedComponentIn (frontier C) b = B) (hAB : A ≠ B)
    (p d : HyperbolicSurfaceC1CurvePiece M)
    (hpA : p.curve 0 ∈ A) (hpB : p.curve 1 ∈ B)
    (hdA : d.curve 0 ∈ A) (hdB : d.curve 1 ∈ B)
    (hminp : ∀ q : RiemannSurfaceRectifiableCurvePiece (threeBoundaryQuotientRiemannSurface D),
      range q.curve ⊆ closure C → q.curve 0 ∈ A → q.curve 1 ∈ B →
        ENNReal.ofReal p.length ≤ (M).rectifiableCurveLength q)
    (hmind : ∀ q : RiemannSurfaceRectifiableCurvePiece (threeBoundaryQuotientRiemannSurface D),
      range q.curve ⊆ closure C → q.curve 0 ∈ A → q.curve 1 ∈ B →
        ENNReal.ofReal d.length ≤ (M).rectifiableCurveLength q) :
    p.curve 0 = d.curve 0 ∧ p.curve 1 = d.curve 1 := by
  apply annularOriginal_shortest_seam_endpoints_unique E r x hE hr hin hout
    A B hA hB hAB p.toRectifiable d.toRectifiable hpA hpB hdA hdB
  · intro q hqC hqA hqB
    rw [p.toRectifiable_length]
    exact hminp q hqC hqA hqB
  · intro q hqC hqA hqB
    rw [d.toRectifiable_length]
    exact hmind q hqC hqA hqB

end LowDimensionalTopology.Geometry.Hyperbolic
