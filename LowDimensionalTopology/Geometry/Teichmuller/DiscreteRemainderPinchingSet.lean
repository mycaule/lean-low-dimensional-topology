/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.DiscreteRemainderZeroCurve

/-! Finite canonical control of the thin part of a discrete dominating ray. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
variable {e : X ≃ₜ PolygonQuotient g}
variable (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R
  (Nat.lt_of_succ_le hg) e)
variable (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
  Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))

variable (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hgenus)

local notation "A₀" => EssentialSimpleFreeClass X
local notation "ι" => geometricIntersectionNumber R hg hgenus hGeom

local notation "P₀" => ProjectiveNonnegativeSpectrum X
local notation "C₀" => frickeMarkedLengthSpectrumProjectiveClosure R hg hgenus hA hAlt
local notation "I₀" => frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt
local notation "B₀" => originalThurstonBoundary R hg hgenus hGeom
local notation "V₀" => NonzeroNonnegativeSpectrum X
local notation "W₀" => Ioi (0 : ℝ)
local notation "π₀" => projectivizeNonnegativeSpectrum (X := X)
local notation "L₀" => frickeMarkedLengthSpectrum R hg hgenus hA hAlt

local notation "J₀" => Fin (3 * g - 3)
local notation "L₁" => J₀ → EssentialSimpleCircle X

local notation "j₀" => projectiveIntersectionSpectrum R hg hgenus hGeom
local notation "K₀" => (fun a₀ => C₀ a₀ \ range (I₀ a₀))


local notation "N₀" => NonnegativeSpectrum X
local notation "D₀" => nativeNonnegativeLengthImage R hg hgenus hA hAlt
local notation "Y₀" => nativeNonnegativeLengthHomeomorph R hg hgenus hA hAlt

local notation "M₁" => ClosedHyperbolicSurface.model (ClosedRiemannSurface.hyperbolicOfGenusGeTwo R hg hgenus)
local notation "P₁" => (J₀ → Ioi (0 : ℝ)) × (J₀ → ℝ)


set_option quotPrecheck false in
local notation "T₁" => TeichmullerSpace.{0,0} R
local notation "ℓ" => markedLengthSpectrum R hg hgenus

/-- The simple zero classes disjoint from *all* simple zero classes.
This set uses only the spectrum, with no choice of approximating metrics. -/
def isolatedZeroClasses (f : N₀) : Set A₀ :=
  {a | (f a : ℝ) = 0 ∧ ∀ b, (f b : ℝ) = 0 → ι a b = 0}

theorem isolatedZeroClasses_finite (f : N₀) :
    (isolatedZeroClasses R hg hgenus hGeom f).Finite :=
  finite_disjoint_simple_classes R hg hgenus hGeom _ (fun _ ha _ hb _ => ha.2 _ hb.1)

theorem discrete_remainder_isolatedZeroClasses_nonempty
    (a₀ : A₀) (f : V₀) (hf : π₀ f ∈ K₀ a₀) (hd : WDiscretelyValued f.val) :
    (isolatedZeroClasses R hg hgenus hGeom f.val).Nonempty := by
  obtain ⟨b,y,hb,ht,hy⟩ := discrete_remainder_pinches_fixed_curve R hg hgenus hA hAlt a₀ f hf hd
  refine ⟨b,hb,?_⟩
  intro a ha
  obtain ⟨B,hB⟩ := hy a ha
  exact (eventually_disjoint_of_short_and_bounded R hg hgenus hGeom y
    (fun _ => b) ht a B hB).exists.choose_spec

/-- A finite sample from the zeros detects *every* non-isolated zero,
even when there are infinitely many zeros or the zero set is empty. -/
theorem finite_isolatedZeroClasses_test (f : N₀) :
    ∃ F : Finset A₀, (∀ b ∈ F, (f b : ℝ) = 0) ∧
      ∀ a, (f a : ℝ) = 0 → (∀ b ∈ F, ι a b = 0) → a ∈ isolatedZeroClasses R hg hgenus hGeom f := by
  classical
  obtain ⟨S,hS,_,hmax⟩ := exists_maximal_disjoint_zero_classes R hg hgenus hGeom f
  let T := {a : A₀ | a ∈ S ∧ a ∉ isolatedZeroClasses R hg hgenus hGeom f}
  have hfin : T.Finite := S.finite_toSet.subset fun _ h => h.1
  have ht (a : T) : ∃ b, (f b : ℝ) = 0 ∧ ι a.val b ≠ 0 := by
    by_contra! h
    exact a.property.2 ⟨hS _ a.property.1,h⟩
  choose c hc hi using ht
  have hT : Finite T := hfin
  let V := (Set.finite_range c).toFinset
  refine ⟨S ∪ V,?_,?_⟩
  · intro b hb
    rcases Finset.mem_union.mp hb with h | h
    · exact hS b h
    · obtain ⟨a,rfl⟩ := (Set.finite_range c).mem_toFinset.mp h
      exact hc a
  · intro a ha hx
    have h := hmax a ha fun b hb => hx b (Finset.mem_union_left _ hb)
    by_contra hn
    let z : T := ⟨a,h,hn⟩
    exact hi z (hx (c z)
      (Finset.mem_union_right _ ((Set.finite_range c).mem_toFinset.mpr (mem_range_self z))))

end LowDimensionalTopology.Geometry.Teichmuller
