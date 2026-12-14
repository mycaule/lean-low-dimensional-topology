/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsPeriodicClocks

/-! From geometric seam feet and true gaps to a cyclic positive matrix expression. -/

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

/-- Unit clocks based at projected feet in the same labelled gap. -/
def IsPantsGapFormula (x : P₁) (α β : ℝ → ℍ) : Prop :=
  ∃ i j k : J, let a := (x.1 i).val / 2
    let b := (x.1 j).val / 2
    let c := (x.1 k).val / 2
    (∀ u v : ℝ, cosh (dist (α u) (β v)) = cosh (u - v) +
      pantsSeamCoefficient a b c * cosh u * cosh v) ∨
    (∀ u v : ℝ, cosh (dist (α u) (β v)) = cosh (u - v) +
      2 * pantsReturnProfile a b c u * pantsReturnProfile a b c v)

def FootClockSpacing (x : P₁) (p : ℍ → X) (Z : J → Set X) (foot : J → X → Prop) : Prop :=
  ∀ j (β : ℝ → ℍ), IsHGeodesicParam β → p '' range β = Z j →
    ∀ s, foot j (p (β 0)) → foot j (p (β s)) →
      ∃ a m : ℤ, s = (a : ℝ) * x.2 j + (m : ℝ) / 2 * (x.1 j).val

omit [TopologicalSpace X] in
theorem IsPantsGapFormula.exists_code {x : P₁} {α β : ℝ → ℍ} (hc : IsPantsGapFormula x α β)
    {foot : J → X → Prop} (hs : FootClockSpacing x p Z foot)
    (j : J) (hβ : IsHGeodesicParam β) (ht : p '' range β = Z j)
    (h₀ : foot j (p (β 0))) {γ : ℝ → ℍ} (hγ : Isometry γ)
    (hr : range γ = range β) (h₁ : foot j (p (γ 0))) :
    ∃ g : PantsGapCode J, ∀ u v, (g.matrix x).length u v = dist (α u) (γ v) := by
  obtain ⟨rev,s,he⟩ := same_cuff_clock_change γ β hγ hβ.1 hr
  have he₀ := he 0
  simp only [neg_zero, ite_self, zero_add] at he₀
  obtain ⟨a,m,hm⟩ := hs j β hβ ht s h₀ (he₀ ▸ h₁)
  obtain ⟨i,k,l,h⟩ := hc
  let g (r : Bool) : PantsGapCode J := ⟨i,k,l,j,r,rev,a,m⟩
  have he' (r : Bool) (v : ℝ) : γ v = β ((g r).terminal x v) := by
    unfold PantsGapCode.terminal PantsGapCode.offset
    rw [he v,hm]
  rcases h with h | h
  · refine ⟨g false,fun u v =>
      PantsTransfer.eq_of_cosh_eq (PantsTransfer.nonneg ..) dist_nonneg ?_⟩
    rw [(g false).cosh_seam rfl,he' false,h]
  · refine ⟨g true,fun u v =>
      PantsTransfer.eq_of_cosh_eq (PantsTransfer.nonneg ..) dist_nonneg ?_⟩
    rw [(g true).cosh_return rfl,he' true,h]

theorem pointwisePantsPeriod_of_geometric_gaps
    {x : P₁} {foot : J → X → Prop} (hs : FootClockSpacing x p Z foot)
    {n : ℕ} (d : NativeMulticutCrossingPeriodData p Γ Z reference b T n)
    (hn : 0 < n) (hdeck : ∀ z : ℍ, p (d.deck • z) = p z)
    (hgap : ∀ i : Fin n, ∃ α β : ℝ → ℍ, IsHGeodesicParam α ∧ IsHGeodesicParam β ∧
      range α = range (fun t => d.normalizer i.castSucc • imaginaryAxisParam t) ∧
      range β = range (fun t => d.normalizer i.succ • imaginaryAxisParam t) ∧
      foot (d.label i.castSucc) (p (α 0)) ∧ foot (d.label i.succ) (p (β 0)) ∧
      IsPantsGapFormula x α β) : PointwisePantsPeriod x T := by
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n =>
    choose α β hα hβ rα rβ fα fβ hform using hgap
    have hi (j : Fin (n + 2)) : Isometry (extendCuffClocks d α j) := by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [extendCuffClocks_last]
        exact (isometry_smul ℍ d.deck).comp (hα 0).1
      · rw [extendCuffClocks_castSucc]
        exact (hα i).1
    have hf (j : Fin (n + 2)) : foot (d.label j) (p (extendCuffClocks d α j 0)) := by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [d.label_last,extendCuffClocks_last,hdeck]
        exact fα 0
      · rw [extendCuffClocks_castSucc]
        exact fα i
    have h (i : Fin (n + 1)) := (hform i).exists_code hs (d.label i.succ) (hβ i)
      (by rw [rβ,d.trace]) (fβ i) (hi i.succ)
      ((extendCuffClocks_range d α rα _).trans (rβ i).symm) (hf _)
    choose g hg using h
    refine ⟨n,g,?_⟩
    simp only [PantsGapCode.distance,hg]
    exact cyclic_minimum_of_boundary_clocks d α rα

end LowDimensionalTopology.Geometry.Teichmuller
