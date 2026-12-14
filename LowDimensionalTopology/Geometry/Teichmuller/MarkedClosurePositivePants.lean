/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.GeneralFiniteDehnPositivity
public import LowDimensionalTopology.Geometry.Surfaces.PositivePantsBoundaryCover
public import LowDimensionalTopology.Geometry.Teichmuller.NativePantsBoundaryCollar

/-! Positive pants systems for every projective marked limit, without a chart assumption. -/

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

/-- Positivity propagates for any point of the compactification, including
potential extra rays outside the known intersection-spectrum boundary. -/
theorem positiveBoundaryDehnGrowth_of_mem_markedLengthClosure
    (a₀ : A₀) (f : V₀)
    (hf : π₀ f ∈ markedLengthSpectrumProjectiveClosure R hg hgenus a₀) :
    PositiveBoundaryDehnGrowth R hg hgenus hGeom f := by
  intro c A hA ho a ha hcore b hi hc
  obtain ⟨d, rfl⟩ := Quotient.exists_rep b
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ((f.val d.freeClass : ℝ) / (f.val c.freeClass : ℝ) + 1))
  refine ⟨N + 1, Nat.succ_pos _, ?_⟩
  intro n hn
  have hn' : (N : ℝ) < n := by exact_mod_cast hn
  have hh := (markedLengthClosure_weakened_mul_le_each_dehn_pow_of_intersection_pos
    R hg hgenus hGeom c d hi A hA ho a ha hcore (Nat.lt_of_succ_le (by omega : 1 ≤ n))
    a₀ f hf).1
  have hl := (div_lt_iff₀ hc).mp
    (show (f.val d.freeClass : ℝ) / (f.val c.freeClass : ℝ) < (n : ℝ) / 2 - 1 by linarith)
  have hstep := hl.trans_le hh
  exact (lt_add_iff_pos_right _).mp hstep

/-- A valid indexed family of original closed geodesic pants curves. -/
def indexedReferencePants : Set (L₁) :=
  {L | Function.Injective (fun j => range (L j).val) ∧
    IsGeodesicDecomposingSystem (R.hyperbolicOfGenusGeTwo hg hgenus).model
      (range (fun j => range (L j).val))}

include hGeom in
/-- Every ray in the full marked closure admits an actual positive decomposition. -/
theorem markedLengthClosure_positive_pants (a₀ : A₀) (w : P₀)
    (hw : w ∈ markedLengthSpectrumProjectiveClosure R hg hgenus a₀) :
    ∃ L ∈ indexedReferencePants R hg hgenus,
      w ∈ finiteSpectrumProjectiveDomain Finset.univ (fun j => (L j).freeClass) := by
  obtain ⟨f, rfl⟩ := Quotient.exists_rep w
  have hgrowth :=
    positiveBoundaryDehnGrowth_of_mem_markedLengthClosure R hg hgenus hGeom a₀ f hw
  obtain ⟨L, hi, hs, hp⟩ := exists_positive_geodesic_pants_of_dehnGrowth
    R hg hgenus hGeom f hgrowth
  exact ⟨L, ⟨hi, hs⟩, f, fun j _ => hp j, rfl⟩

include hGeom in
/-- One finite list of reference geodesic pants systems suffices for the
entire compactification, regardless of the limiting zero coordinates. -/
theorem frickeClosure_finite_pants_cover (a₀ : A₀) :
    ∃ S : Finset (L₁), (∀ L ∈ S, L ∈ indexedReferencePants R hg hgenus) ∧
      ∀ w ∈ C₀ a₀, ∃ L ∈ S,
        w ∈ finiteSpectrumProjectiveDomain Finset.univ (fun j => (L j).freeClass) := by
  classical
  have : Nonempty J₀ := ⟨⟨0, by omega⟩⟩
  let V (L : indexedReferencePants R hg hgenus) :=
    finiteSpectrumProjectiveDomain Finset.univ (fun j => (L.val j).freeClass)
  obtain ⟨S, hS⟩ := (isCompact_frickeMarkedLengthSpectrumProjectiveClosure R hg hgenus
    hA hAlt a₀).elim_finite_subcover V
      (fun _ => isOpen_finiteSpectrumProjectiveDomain _ Finset.univ_nonempty _) (by
        rw [frickeMarkedLengthSpectrumProjectiveClosure_eq]
        intro w hw
        obtain ⟨L, hL, h⟩ := markedLengthClosure_positive_pants R hg hgenus hGeom a₀ w hw
        exact mem_iUnion.mpr ⟨⟨L, hL⟩, h⟩)
  refine ⟨S.image Subtype.val, ?_, ?_⟩
  · intro L hL
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hL
    exact i.property
  · intro w hw
    obtain ⟨i, hi, hv⟩ := mem_iUnion₂.mp (hS hw)
    exact ⟨i.val, Finset.mem_image_of_mem _ hi, hv⟩

end LowDimensionalTopology.Geometry.Teichmuller
