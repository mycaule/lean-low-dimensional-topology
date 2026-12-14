/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsFrickePointwiseCriterion
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.AxisRegionOrientation

/-! Closing an arbitrary system of unit speed boundary coordinates across the deck period. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

open Real


open scoped UpperHalfPlane
open Hyperbolic
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

variable {X J : Type} [TopologicalSpace X] {p : ℍ → X}
    {Γ : Subgroup Deck} {Z : J → Set X} {reference : J → Deck}
    {b : LiZhongQC.Loop X} {T : ℝ}
local notation "P₁" => (J → Ioi (0 : ℝ)) × (J → ℝ)

theorem same_cuff_clock_change (α β : ℝ → ℍ) (hα : Isometry α) (hβ : Isometry β)
    (h : range α = range β) :
    ∃ (rev : Bool) (s : ℝ), ∀ u : ℝ, α u = β ((if rev then -u else u) + s) := by
  have he (u : ℝ) : ∃ v, β v = α u := by
    change α u ∈ range β
    rw [← h]
    exact mem_range_self _
  choose f hf using he
  have hi : Isometry f := Isometry.of_dist_eq (by
    intro u v
    rw [← hβ.dist_eq,hf,hf,hα.dist_eq])
  rcases real_isometry_affine_cases f hi with h' | h'
  · exact ⟨false,f 0,fun u => by simpa only [Bool.false_eq_true,ite_false,h' u,add_comm]
      using (hf u).symm⟩
  · exact ⟨true,f 0,fun u => by simpa only [ite_true,h' u,sub_eq_add_neg,add_comm]
      using (hf u).symm⟩

variable {n : ℕ} (d : NativeMulticutCrossingPeriodData p Γ Z reference b T (n + 1))

def extendCuffClocks (α : Fin (n + 1) → ℝ → ℍ) : Fin (n + 2) → ℝ → ℍ :=
  Fin.lastCases (fun t => d.deck • α 0 t) α

theorem extendCuffClocks_castSucc (α : Fin (n + 1) → ℝ → ℍ) (i : Fin (n + 1)) :
    extendCuffClocks d α i.castSucc = α i := Fin.lastCases_castSucc i

theorem extendCuffClocks_last (α : Fin (n + 1) → ℝ → ℍ) :
    extendCuffClocks d α (Fin.last (n + 1)) = (fun t => d.deck • α 0 t) := Fin.lastCases_last

theorem extendCuffClocks_first (α : Fin (n + 1) → ℝ → ℍ) :
    extendCuffClocks d α 0 = α 0 := extendCuffClocks_castSucc d α 0

theorem extendCuffClocks_range (α : Fin (n + 1) → ℝ → ℍ)
    (ha : ∀ i, range (α i) = range (fun t => d.normalizer i.castSucc • imaginaryAxisParam t))
    (j : Fin (n + 2)) :
    range (extendCuffClocks d α j) = range (fun t => d.normalizer j • imaginaryAxisParam t) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [extendCuffClocks_last,d.normalizer_last]
    have h₀ := ha 0
    rw [Fin.castSucc_zero] at h₀
    simp only [mul_smul]
    exact (range_comp (d.deck • · : ℍ → ℍ) (α 0)).trans
      ((congrArg ((d.deck • · : ℍ → ℍ) '' ·) h₀).trans (range_comp _ _).symm)
  · rw [extendCuffClocks_castSucc,ha]

/-- Replacing all initial clocks simultaneously leaves the true
minimum unchanged. The last lift uses the period translate of clock zero. -/
theorem cyclic_minimum_of_boundary_clocks (α : Fin (n + 1) → ℝ → ℍ)
    (ha : ∀ i, range (α i) = range (fun t => d.normalizer i.castSucc • imaginaryAxisParam t)) :
    IsLeast (range fun u => ∑ i : Fin (n + 1),
      dist (α i (PantsTransfer.closeClock u i.castSucc))
        (extendCuffClocks d α i.succ (PantsTransfer.closeClock u i.succ))) T := by
  let F (u : Fin (n + 1) → ℝ) : d.CyclicPoints := by
    refine ⟨fun i => extendCuffClocks d α i (PantsTransfer.closeClock u i),fun i => ?_,?_⟩
    · rw [← extendCuffClocks_range d α ha i]
      exact mem_range_self _
    · dsimp only
      rw [extendCuffClocks_last,extendCuffClocks_first,PantsTransfer.closeClock_first,
        PantsTransfer.closeClock_last]
  have hF (u : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : (F u).val i.castSucc = α i (u i) := by
    simp only [F, extendCuffClocks_castSucc,PantsTransfer.closeClock,Fin.lastCases_castSucc]
  have hsur : Function.Surjective F := by
    intro x
    have h (i : Fin (n + 1)) : ∃ t, α i t = x.val i.castSucc := by
      change _ ∈ range (α i)
      rw [ha]
      exact x.property.1 _
    choose u hu using h
    refine ⟨u,Subtype.ext (funext fun j => ?_)⟩
    refine Fin.lastCases ?_ (fun i => (hF u i).trans (hu i)) j
    rw [(F u).property.2,x.property.2]
    exact congrArg (d.deck • ·) ((hF u 0).trans (hu 0))
  have hl : IsLeast (range (d.periodCost ∘ F)) T := by
    rw [hsur.range_comp]
    exact d.periodCost_isLeast
  change IsLeast (range fun u => d.periodCost (F u)) T at hl
  simpa only [NativeMulticutCrossingPeriodData.periodCost, F,
    extendCuffClocks_castSucc] using hl

end LowDimensionalTopology.Geometry.Teichmuller
