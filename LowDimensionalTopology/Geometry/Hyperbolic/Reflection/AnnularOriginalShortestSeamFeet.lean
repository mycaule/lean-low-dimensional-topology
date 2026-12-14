/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularShortestSeamCuffEndpoints
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularCuffReflectionFixedPoints

/-! Every given globally shortest original annular seam between different
actual cuffs has endpoints fixed by the same original J. The original
parameters internally supply all lift, chamber and six-foot geometry. The
literal same-cuff BV phase is therefore a half-period: endpoints belong to
the two actual reflection-fixed feet, and their relative phase has square one.
The given curve and its complete rectifiable minimum remain unchanged. -/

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
local notation "J" => annularPairDiscQuotientReflection E r x hE hr hin hout

/-- Every given original rectifiable globally shortest seam between two
distinct actual original cuffs has both endpoints fixed by the same original
annular reflection. All six-foot, lift and chamber geometry is produced
internally from the original strict parameters. -/
theorem annularOriginal_shortest_seam_endpoints_fixed
    (A B : Set (MobiusDomainQuotient (D).domain))
    (hA : ∃ a ∈ frontier C, connectedComponentIn (frontier C) a = A)
    (hB : ∃ b ∈ frontier C, connectedComponentIn (frontier C) b = B) (hAB : A ≠ B)
    (p : RiemannSurfaceRectifiableCurvePiece (threeBoundaryQuotientRiemannSurface D))
    (hpA : p.curve 0 ∈ A) (hpB : p.curve 1 ∈ B)
    (hmin : ∀ q : RiemannSurfaceRectifiableCurvePiece (threeBoundaryQuotientRiemannSurface D),
      range q.curve ⊆ closure C → q.curve 0 ∈ A → q.curve 1 ∈ B →
        (M).rectifiableCurveLength p ≤ (M).rectifiableCurveLength q) :
    J (p.curve 0) = p.curve 0 ∧ J (p.curve 1) = p.curve 1 := by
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
  have hij : i ≠ j := by
    rintro rfl
    exact hAB (hi.symm.trans hj)
  let L : Fin 3 → HalfPlaneLine := ![K12, K31, K23]
  have htrace (k : Fin 3) : range (q k).curve = (M).halfPlaneCover '' (L k).carrier := by
    fin_cases k
    · exact ht0
    · exact ht1
    · exact ht2
  have hAi : A = (M).halfPlaneCover '' (L i).carrier := hi.symm.trans (htrace i)
  have hBj : B = (M).halfPlaneCover '' (L j).carrier := hj.symm.trans (htrace j)
  rw [hAi] at hpA hmin
  rw [hBj] at hpB hmin
  exact annularSixFeet_original_shortest_seam_endpoints_fixed E r x hE hr hin hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
    Q hvertex hside i j hij p hpA hpB hmin


/-- The exact all-rectifiable minimum field of a given original FN C1
seam directly implies the same two original reflection-fixed endpoints. -/
theorem annularOriginal_shortest_c1_seam_endpoints_fixed
    (A B : Set (MobiusDomainQuotient (D).domain))
    (hA : ∃ a ∈ frontier C, connectedComponentIn (frontier C) a = A)
    (hB : ∃ b ∈ frontier C, connectedComponentIn (frontier C) b = B) (hAB : A ≠ B)
    (p : HyperbolicSurfaceC1CurvePiece M) (hpA : p.curve 0 ∈ A) (hpB : p.curve 1 ∈ B)
    (hmin : ∀ q : RiemannSurfaceRectifiableCurvePiece (threeBoundaryQuotientRiemannSurface D),
      range q.curve ⊆ closure C → q.curve 0 ∈ A → q.curve 1 ∈ B →
        ENNReal.ofReal p.length ≤ (M).rectifiableCurveLength q) :
    J (p.curve 0) = p.curve 0 ∧ J (p.curve 1) = p.curve 1 := by
  apply annularOriginal_shortest_seam_endpoints_fixed E r x hE hr hin hout A B hA hB hAB
    p.toRectifiable hpA hpB
  intro q hqC hqA hqB
  rw [p.toRectifiable_length]
  exact hmin q hqC hqA hqB

/-- The exact original two reflection-fixed feet on each actual cuff are
also the only possible endpoints of every given globally shortest original
seam. Their literal original BV phase is a half-period. -/
theorem annularPair_original_shortest_seam_foot_classification :
    ∃ q : Fin 3 → OriginalClosedGeodesic M,
      ∃ hq : ∀ i, Function.Injective ((q i).periodic.lift :
        AddCircle (1 : ℝ) → MobiusDomainQuotient (D).domain),
      (∀ i, LiZhongQC.Covers (M).halfPlaneCover
        (annularPeripheralMatrix E r x (zero_lt_one.trans hE) hr i) (q i).toLoop) ∧
      Function.Injective (fun i => range (q i).curve) ∧
      range (fun i => range (q i).curve) =
        {T | ∃ a ∈ frontier C, connectedComponentIn (frontier C) a = T} ∧
      ∃ c₀ c₁ : (i : Fin 3) → range (q i).curve,
        (∀ i, c₀ i ≠ c₁ i ∧ originalCuffTwistPhase (q i) (hq i) (c₀ i) (c₁ i) = -1) ∧
        ∀ (i j : Fin 3), i ≠ j →
          ∀ p : RiemannSurfaceRectifiableCurvePiece (threeBoundaryQuotientRiemannSurface D),
          ∀ hp₀ : p.curve 0 ∈ range (q i).curve, ∀ hp₁ : p.curve 1 ∈ range (q j).curve,
          (∀ r : RiemannSurfaceRectifiableCurvePiece (threeBoundaryQuotientRiemannSurface D),
            range r.curve ⊆ closure C → r.curve 0 ∈ range (q i).curve → r.curve 1 ∈ range (q j).curve →
              (M).rectifiableCurveLength p ≤ (M).rectifiableCurveLength r) →
          (⟨p.curve 0, hp₀⟩ = c₀ i ∨ ⟨p.curve 0, hp₀⟩ = c₁ i) ∧
          (⟨p.curve 1, hp₁⟩ = c₀ j ∨ ⟨p.curve 1, hp₁⟩ = c₁ j) ∧
          originalCuffTwistPhase (q i) (hq i) (c₀ i) ⟨p.curve 0, hp₀⟩ ^ 2 = 1 ∧
          originalCuffTwistPhase (q j) (hq j) (c₀ j) ⟨p.curve 1, hp₁⟩ ^ 2 = 1 := by
  obtain ⟨q, hq, hcov, hinj, hall, c₀, c₁, hfeet⟩ :=
    annularPair_original_cuff_exact_fixed_points E r x hE hr hin hout
  refine ⟨q, hq, hcov, hinj, hall, c₀, c₁, fun i => ⟨(hfeet i).1, (hfeet i).2.2.1⟩, ?_⟩
  intro i j hij p hp₀ hp₁ hmin
  have hA := hall.subset (mem_range_self i)
  have hB := hall.subset (mem_range_self j)
  have hne : range (q i).curve ≠ range (q j).curve := hinj.ne hij
  obtain ⟨hs, ht⟩ := annularOriginal_shortest_seam_endpoints_fixed E r x hE hr hin hout
    (range (q i).curve) (range (q j).curve) hA hB hne p hp₀ hp₁ hmin
  have hstart := ((hfeet i).2.2.2.1 ⟨p.curve 0, hp₀⟩).mp hs
  have hend := ((hfeet j).2.2.2.1 ⟨p.curve 1, hp₁⟩).mp ht
  refine ⟨hstart, hend, ?_, ?_⟩
  · rcases hstart with he | he
    · rw [he, originalCuffTwistPhase_self]
      simp
    · rw [he, (hfeet i).2.2.1]
      simp
  · rcases hend with he | he
    · rw [he, originalCuffTwistPhase_self]
      simp
    · rw [he, (hfeet j).2.2.1]
      simp

end LowDimensionalTopology.Geometry.Hyperbolic
