/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AnnularSimpleChordClassification
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularAllReturningSeamClocks
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularSignedSeamClocks

/-! Exact signed clock formulas on every standard pair, retaining the actual projected seam feet. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian Surfaces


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

local notation "M" => threeBoundaryQuotientModel D
  (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
local notation "H" => annularHalfCuffLength E r x hE hr
local notation "V₆" => (![p12,p21,p23,p32,p31,p13] : Fin 6 → ℍ)

private def HasSixFootFormula {X : Type} (p : ℍ → X) (V : Fin 6 → ℍ) (h : Fin 3 → ℝ)
    (A B : Set ℍ) : Prop :=
    ∃ (i j k : Fin 3) (α β : ℝ → ℍ), IsHGeodesicParam α ∧ IsHGeodesicParam β ∧
      range α = A ∧ range β = B ∧
      (∃ l : Fin 6, p (α 0) = p (V l)) ∧
      (∃ l : Fin 6, p (β 0) = p (V l)) ∧
      ((∀ u v : ℝ, Real.cosh (dist (α u) (β v)) = Real.cosh (u - v) +
        pantsSeamCoefficient (h i) (h j) (h k) * Real.cosh u * Real.cosh v) ∨
       (∀ u v : ℝ, Real.cosh (dist (α u) (β v)) = Real.cosh (u - v) +
        2 * pantsReturnProfile (h i) (h j) (h k) u * pantsReturnProfile (h i) (h j) (h k) v))

private theorem HasSixFootFormula.symm {X : Type} {p : ℍ → X} {V : Fin 6 → ℍ} {h : Fin 3 → ℝ}
    {A B : Set ℍ} (hAB : HasSixFootFormula p V h A B) : HasSixFootFormula p V h B A := by
  obtain ⟨i,j,k,α,β,hα,hβ,rα,rβ,fα,fβ,h⟩ := hAB
  refine ⟨i,j,k,β,α,hβ,hα,rβ,rα,fβ,fα,?_⟩
  rcases h with h | h
  · left
    intro u v
    rw [dist_comm,h,← neg_sub v u,Real.cosh_neg]
    ring
  · right
    intro u v
    rw [dist_comm,h,← neg_sub v u,Real.cosh_neg]
    ring

theorem annularSixFeet_standard_pair_clocks
    (h12 : (S 0).OrthogonalAt K12 p12) (h21 : (S 1).OrthogonalAt K12 p21)
    (h23 : (S 1).OrthogonalAt K23 p23) (h32 : (S 2).OrthogonalAt K23 p32)
    (h31 : (S 2).OrthogonalAt K31 p31) (h13 : (S 0).OrthogonalAt K31 p13)
    (A B : Set ℍ) (hs : StandardPantsPair S C A B) :
    ∃ (i j k : Fin 3) (α β : ℝ → ℍ), IsHGeodesicParam α ∧ IsHGeodesicParam β ∧
      range α = A ∧ range β = B ∧
      (∃ l : Fin 6, (M).halfPlaneCover (α 0) = (M).halfPlaneCover (V₆ l)) ∧
      (∃ l : Fin 6, (M).halfPlaneCover (β 0) = (M).halfPlaneCover (V₆ l)) ∧
      ((∀ u v : ℝ, Real.cosh (dist (α u) (β v)) = Real.cosh (u - v) +
        pantsSeamCoefficient (H i) (H j) (H k) * Real.cosh u * Real.cosh v) ∨
       (∀ u v : ℝ, Real.cosh (dist (α u) (β v)) = Real.cosh (u - v) +
        2 * pantsReturnProfile (H i) (H j) (H k) u * pantsReturnProfile (H i) (H j) (H k) v)) := by
  let F := HasSixFootFormula (M).halfPlaneCover V₆ H
  change F A B
  have seam (s : Fin 3) :
      F ((C (![0,0,1] s)).carrier) ((C (![1,2,2] s)).carrier) := by
    obtain ⟨α,β,hα,hβ,rα,rβ,h₀,h₁,he,_⟩ :=
      annularSixFeet_exists_signed_cuff_clocks E r x hE hr hin hout
        K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13 s
    refine ⟨![0,0,1] s,![1,2,2] s,![2,1,0] s,α,β,hα,hβ,?_,?_,?_,?_,Or.inl he⟩
    · fin_cases s <;> exact rα
    · fin_cases s <;> exact rβ
    · refine ⟨![0,1,4] s,?_⟩
      rw [h₀]
      fin_cases s <;> rfl
    · refine ⟨![5,2,3] s,?_⟩
      rw [h₁]
      fin_cases s <;> rfl
  have ret (i : Fin 3) :
      F (C i).carrier ((S (![2,1,0] i)).reflection '' (C i).carrier) := by
    obtain ⟨α,hα,rα,h₀,_,hβ,_,he,_⟩ :=
      annularSixFeet_exists_all_returning_clocks E r x hE hr hin hout
        K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13 i
    let N := S (![2,1,0] i)
    let J := S (![0,0,1] i)
    have hf : J.reflection (α 0) = α 0 := by
      rw [J.reflection_fixed_iff,h₀]
      fin_cases i
      · exact h12.1
      · exact h13.1
      · exact h23.1
    have hpr : (M).halfPlaneCover (N.reflection (α 0)) = (M).halfPlaneCover (α 0) := by
      have h := annularMirrorProduct_original_cover_invariant E r x hE hr hin hout
        (![2,1,0] i) (![0,0,1] i) (α 0)
      rw [reflectionProductSL_action,hf] at h
      exact h
    have hfoot : (M).halfPlaneCover (α 0) = (M).halfPlaneCover (V₆ (![0,5,2] i)) := by
      rw [h₀]
      fin_cases i <;> rfl
    refine ⟨i,![1,0,0] i,![2,2,1] i,α,N.reflection ∘ α,hα,hβ,rα,?_,
      ⟨_,hfoot⟩,⟨_,hpr.trans hfoot⟩,Or.inr he⟩
    rw [range_comp,rα]
  rcases hs with ⟨i,k,hik,rfl,rfl⟩ | ⟨i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · fin_cases i <;> fin_cases k
    · contradiction
    · exact seam 0
    · exact seam 1
    · exact HasSixFootFormula.symm (seam 0)
    · contradiction
    · exact seam 2
    · exact HasSixFootFormula.symm (seam 1)
    · exact HasSixFootFormula.symm (seam 2)
    · contradiction
  · exact ret i
  · exact HasSixFootFormula.symm (ret i)

end LowDimensionalTopology.Geometry.Hyperbolic
