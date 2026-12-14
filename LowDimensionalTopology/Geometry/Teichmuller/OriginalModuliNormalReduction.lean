/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalModuliChartReduction
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalModuliGermDimension
public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticGermDimension
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalModuliHolomorphicSheaf

/-! Reducing the original moduli presentation to ordinary analytic germs
and finite linear invariant theory. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
variable {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
variable (hΓ : LiZhongQC.IsFuchsian Γ) {p : UpperHalfPlane → X}
variable (hp : letI := R.toRiemannAtlas.toChartedSpace;
  LiZhongQC.IsUniformization Γ p)

local notation "E" => Fin (3 * g - 3) → ℂ
local notation "Q" => CompactGenusModuliSpace g
local notation "hfree" =>
  @LiZhongQC.s27g_actsFreely X inferInstance R.toRiemannAtlas.toChartedSpace Γ p hp
local notation "Bers" => TeichmullerSpace.bersCoordinates R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hfree hp


open TeichmullerSpace
local notation "G" => gammaBersCoordinates R hg hgenus hΓ hfree hp
local notation "D" => Set.range Bers

local notation "π" => originalModuliAmbientProjection R hg hgenus hΓ hp



open QuotientGerm

theorem exists_originalModuliAmbientProjection_bers (m : Q) :
    ∃ a : TeichmullerSpace.{0,0} R, π (Bers a) = m := by
  let : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
  obtain ⟨⟨z, hz⟩, he⟩ :=
    (isQuotientMap_originalModuliBersProjection R hg hgenus hΓ hp).surjective m
  have hm := (originalModuliAmbientProjection_of_mem R hg hgenus hΓ hp z hz).trans he
  obtain ⟨a, rfl⟩ := hz
  exact ⟨a, hm⟩

/-- An unconditional lower bound at every point, including all singular orbits. -/
theorem originalModuliHolomorphicGermRing_krullDim_lower (m : Q) :
    letI : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
    ((3 * g - 3 : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (originalModuliHolomorphicGermRing R hg hgenus hΓ hp m) := by
  let : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
  obtain ⟨a, rfl⟩ := exists_originalModuliAmbientProjection_bers R hg hgenus hΓ hp m
  rw [originalModuliHolomorphicGermRing_krullDim]
  exact coordinate_count_le_analyticGerm_krullDim _

/-- Noetherianity of the ordinary analytic germs gives the exact dimension
of the original quotient germs, regardless of the stabilizer. -/
theorem originalModuliHolomorphicGermRing_dimension_of_noetherian
    (hn : ∀ z : E, IsNoetherianRing (analyticGerms z)) (m : Q) :
    letI : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
    ringKrullDim (originalModuliHolomorphicGermRing R hg hgenus hΓ hp m) =
      ((3 * g - 3 : ℕ) : WithBot ℕ∞) := by
  let : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
  obtain ⟨a, rfl⟩ := exists_originalModuliAmbientProjection_bers R hg hgenus hΓ hp m
  let := hn (Bers a)
  rw [originalModuliHolomorphicGermRing_krullDim, analyticGerms_krullDim_of_noetherian]

/-- The remaining inputs involve only ordinary complex vector spaces.
In particular no quotient-ring or moduli-space assertion is a premise. -/
theorem originalModuli_normal_of_ordinary_analytic_theorems
    (hlin : FiniteLinearAnalyticRealization (3 * g - 3))
    (hn : ∀ z : E, IsNoetherianRing (analyticGerms z))
    (hi : ∀ z : E, IsIntegrallyClosed (analyticGerms z)) :
    HasOriginalModuliNormalAnalyticPresentation R hg hgenus hΓ hp := by
  let : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
  refine ⟨isQuotientMap_originalModuliBersProjection R hg hgenus hΓ hp,
    compactGenusModuli_t2Space R hg hgenus,
    compactGenusModuli_secondCountableTopology R hg hgenus hΓ hp,
    ⟨originalModuliHolomorphicLocalPredicate R hg hgenus hΓ hp,
      originalModuliHolomorphicLocalPredicate_pred R hg hgenus hΓ hp⟩,
    exists_originalModuliHolomorphicSubalgebra R hg hgenus hΓ hp,
    originalModuli_chart_of_linear_realization R hg hgenus hΓ hp hlin, ?_⟩
  intro m
  obtain ⟨a, rfl⟩ := exists_originalModuliAmbientProjection_bers R hg hgenus hΓ hp m
  have hld := originalModuliHolomorphicGermRing_local_domain R hg hgenus hΓ hp (π (Bers a))
  exact ⟨hld.1, originalModuliHolomorphicGermRing_noetherian_of_analyticGerms R hg hgenus
    hΓ hp a (hn _), hld.2, originalModuliHolomorphicGermRing_normal_of_analyticGerms
    R hg hgenus hΓ hp a (hi _),
    originalModuliHolomorphicGermRing_dimension_of_noetherian R hg hgenus hΓ hp hn _⟩

end LowDimensionalTopology.Geometry.Teichmuller
