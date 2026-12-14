/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsSignedGapCost

/-! Passing from a family of actual multicuff periods to a spectral estimate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X J : Type} [TopologicalSpace X]
local notation "T₁" => J → ℝ
local notation "G₁" => T₁ × T₁
local notation "P₁" => (J → Ioi (0 : ℝ)) × T₁
local notation "A₁" => EssentialSimpleFreeClass X
local notation "N₁" => NonnegativeSpectrum X

variable [Fintype J] {n : ℕ}
local notation "U₁" => Fin n → ℝ
local notation "E₁" => G₁ × U₁

/-- All marked metrics use the same number of crossings, while the
distances may vary. A shared free clock appears on both adjoining gaps. -/
def HasPantsPeriodModel (f : P₁ → ℝ) : Prop :=
  ∃ (n : ℕ) (D : Fin n → P₁ → (Fin n → ℝ) → ℝ),
    (∀ i, Nonempty (PantsGapApproximation (D i))) ∧
      ∀ x, IsLeast (range fun u => ∑ i, D i x u) (f x)

open scoped UpperHalfPlane
open Hyperbolic

/-- It suffices to bound actual successive endpoint distances. The test
surface, covering group, lifts, curve and choice of starting frame can
all depend on the parameter, while the cyclic cost formulas stay fixed. -/
theorem hasPantsPeriodModel_of_multicut {f : P₁ → ℝ} (hn : 0 < n)
    (D : Fin n → P₁ → U₁ → ℝ) (hD : ∀ i, Nonempty (PantsGapApproximation (D i)))
    (h : ∀ x, ∃ (Y : Type) (_ : TopologicalSpace Y)
        (p : ℍ → Y) (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
        (Z : J → Set Y) (R : J → Matrix.SpecialLinearGroup (Fin 2) ℝ)
        (b : LiZhongQC.Loop Y) (d : NativeMulticutCrossingPeriodData p Γ Z R b (f x) n)
        (w : U₁ ≃ U₁),
        ∀ i u, D i x u =
          dist (d.normalizer i.castSucc • imaginaryAxisParam (d.cyclicParameters hn (w u) i.castSucc))
            (d.normalizer i.succ • imaginaryAxisParam (d.cyclicParameters hn (w u) i.succ))) :
    HasPantsPeriodModel f := by
  refine ⟨n, D, hD, fun x => ?_⟩
  obtain ⟨Y, _, p, Γ, Z, R, b, d, w, hw⟩ := h x
  have he : (fun u => ∑ i, D i x u) = d.periodClockCost hn ∘ w := by
    funext u
    simp only [Function.comp_apply, hw, d.periodClockCost_eq]
  rw [he, w.surjective.range_comp]
  exact d.periodClockCost_isLeast hn

/-- The non-cuff curves are handled by the cyclic minimum. Cuffs retain
their actual length with zero error. -/
theorem exists_pantsSublinearEstimate_of_periods
    {D : Set (N₁)} {a : J → A₁} {H : D ≃ₜ P₁}
    (hc : ∀ x j, ((H.symm x).val (a j) : ℝ) = (x.1 j).val)
    (hs : ∀ (k : J → ℤ) (b : A₁), ∃ c : A₁,
      ∀ x, (H.symm (shiftPants k x)).val b = (H.symm x).val c)
    (hp : ∀ b ∉ range a, HasPantsPeriodModel (fun x => ((H.symm x).val b : ℝ))) :
    Nonempty (PantsSublinearEstimate D a H) := by
  classical
  have h (b : A₁) : ∃ q : G₁ → ℝ, IsSublinearCost q ∧
      (∀ x, q (pantsVector x) ≤ ((H.symm x).val b : ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : P₁, (∀ j, ε < (x.1 j).val) →
        ((H.symm x).val b : ℝ) ≤ q (pantsVector x) + C := by
    by_cases hb : b ∈ range a
    · obtain ⟨j, rfl⟩ := hb
      obtain ⟨q, hq, he⟩ := exists_sublinear_cuff_cost j
      exact ⟨q, hq, fun x => ((he x).trans (hc x j).symm).le,
        fun ε _ => ⟨0, fun x _ => by rw [add_zero, he, hc]⟩⟩
    obtain ⟨m, ds, hd, hmin⟩ := hp b hb
    exact exists_sublinear_period_cost ds (fun i => Classical.choice (hd i)) hmin
  choose q hq hlow hu using h
  refine ⟨⟨hc, hs, q, hq, fun ε hε b => ?_⟩⟩
  obtain ⟨C, hC⟩ := hu b ε hε
  exact ⟨C, fun x hx => ⟨hlow b x, hC x hx⟩⟩

end LowDimensionalTopology.Geometry.Teichmuller
