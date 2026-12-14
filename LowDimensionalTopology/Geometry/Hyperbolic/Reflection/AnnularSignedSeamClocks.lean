/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalSeamLengths
public import LowDimensionalTopology.Geometry.Hyperbolic.Metric.PantsSeamSignedClocks

/-! Same-direction signed clocks on every pair of distinct original annular
cuffs, based at the actual six feet, with the uniform pants distance bound. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane InnerProductSpace
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian

/-- Half the actual full period of a literal original annular cuff word. -/
def annularHalfCuffLength (E r x : ℝ) (hE : 1 < E) (hr : 0 < r) (i : Fin 3) : ℝ :=
  hTranslationLength (hSLIsometry (annularPeripheralMatrix E r x (zero_lt_one.trans hE) hr i)) / 2

theorem annularHalfCuffLength_pos (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
    (hin : 1 + r < x) (hout : x + r < E) (i : Fin 3) :
    0 < annularHalfCuffLength E r x hE hr i := by
  have hA := annularPeripheralMatrix_hyperbolic E r x hE hr hin hout i
  have ht := (realSLMobius_hyperbolic_iff _ hA.1.1).mp hA
  exact half_pos (hHyperbolic_translationLength_pos _ hA.1.1 ht)

variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "S" => annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
local notation "h" => annularHalfCuffLength E r x hE hr

include hin hout in
/-- For each of the three actual original seams, the unchanged two whole
cuff lines carry same-direction unit clocks based at its actual feet.
The full signed distance formula and uniform additive bounds hold together.
Indices 0,1,2 mean cuff pairs (0,1), (0,2), (1,2). -/
theorem annularSixFeet_exists_signed_cuff_clocks
    (K12 K23 K31 : HalfPlaneLine) (p12 p21 p23 p32 p31 p13 : ℍ)
    (h12 : (S 0).OrthogonalAt K12 p12) (h21 : (S 1).OrthogonalAt K12 p21)
    (h23 : (S 1).OrthogonalAt K23 p23) (h32 : (S 2).OrthogonalAt K23 p32)
    (h31 : (S 2).OrthogonalAt K31 p31) (h13 : (S 0).OrthogonalAt K31 p13)
    (i : Fin 3) :
    let a := h (![0, 0, 1] i)
    let b := h (![1, 2, 2] i)
    let c := h (![2, 1, 0] i)
    ∃ α β : ℝ → ℍ, IsHGeodesicParam α ∧ IsHGeodesicParam β ∧
      range α = (![K12, K12, K31] i).carrier ∧
      range β = (![K31, K23, K23] i).carrier ∧
      α 0 = ![p12, p21, p31] i ∧ β 0 = ![p13, p23, p32] i ∧
      (∀ u v : ℝ, Real.cosh (dist (α u) (β v)) = Real.cosh (u - v) +
        pantsSeamCoefficient a b c * Real.cosh u * Real.cosh v) ∧
      (∀ u v : ℝ, pantsSeamDistanceModel a b c u v ≤ dist (α u) (β v)) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ a → ε ≤ b → ∀ u v : ℝ,
        dist (α u) (β v) ≤ pantsSeamDistanceModel a b c u v + pantsSeamDistanceError ε) := by
  have hpos (k : Fin 3) := annularHalfCuffLength_pos E r x hE hr hin hout k
  have hcos := annularSixFeet_original_seam_cosine_rules E r x hE hr hin hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  change (Real.cosh (dist p12 p13) * Real.sinh (h 0) * Real.sinh (h 1) =
      Real.cosh (h 2) + Real.cosh (h 0) * Real.cosh (h 1)) ∧
    (Real.cosh (dist p21 p23) * Real.sinh (h 0) * Real.sinh (h 2) =
      Real.cosh (h 1) + Real.cosh (h 0) * Real.cosh (h 2)) ∧
    (Real.cosh (dist p32 p31) * Real.sinh (h 1) * Real.sinh (h 2) =
      Real.cosh (h 0) + Real.cosh (h 1) * Real.cosh (h 2)) at hcos
  fin_cases i
  · exact exists_pantsSeam_signed_clocks K12 K31 (S 0) p12 p13 (h 0) (h 1) (h 2)
      ⟨h12.2.1, h12.1, (real_inner_comm _ _).trans h12.2.2⟩
      ⟨h13.2.1, h13.1, (real_inner_comm _ _).trans h13.2.2⟩
      (hpos 0) (hpos 1) (hpos 2).le hcos.1
  · exact exists_pantsSeam_signed_clocks K12 K23 (S 1) p21 p23 (h 0) (h 2) (h 1)
      ⟨h21.2.1, h21.1, (real_inner_comm _ _).trans h21.2.2⟩
      ⟨h23.2.1, h23.1, (real_inner_comm _ _).trans h23.2.2⟩
      (hpos 0) (hpos 2) (hpos 1).le hcos.2.1
  · exact exists_pantsSeam_signed_clocks K31 K23 (S 2) p31 p32 (h 1) (h 2) (h 0)
      ⟨h31.2.1, h31.1, (real_inner_comm _ _).trans h31.2.2⟩
      ⟨h32.2.1, h32.1, (real_inner_comm _ _).trans h32.2.2⟩
      (hpos 1) (hpos 2) (hpos 0).le (by simpa only [dist_comm p31 p32] using hcos.2.2)

end LowDimensionalTopology.Geometry.Hyperbolic
