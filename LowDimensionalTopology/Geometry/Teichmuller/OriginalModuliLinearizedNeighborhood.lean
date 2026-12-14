/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteAnalyticInvariantCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalModuliFixedGerms
public import LowDimensionalTopology.Geometry.Teichmuller.LocalQuotientRestriction

/-! Invariant neighborhoods with the actual local orbit relation and analytic coordinates. -/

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
local notation "hP" => canonicalHandleGroupPresentation g
local notation "G" => gammaBersCoordinates R hg hgenus hΓ hfree hp
local notation "D" => Set.range Bers
local notation "B" => (Equiv.ofInjective Bers (bersCoordinates_injective R hg hgenus hP hΓ hfree hp))

local notation "ρ" => originalModuliBersAction R hg hgenus hΓ hp
local notation "π" => originalModuliAmbientProjection R hg hgenus hΓ hp


variable (a : TeichmullerSpace.{0,0} R)
local notation "H" => MulAction.stabilizer (MappingClassGroup R) a
local notation "F" => MonoidHom.comp ρ (Subgroup.subtype H)

theorem exists_originalModuli_linearized_neighborhood :
    ∃ e : OpenPartialHomeomorph E E,
      Bers a ∈ e.source ∧ e.source ⊆ D ∧ e (Bers a) = 0 ∧
      AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
      (∀ χ : H, ∀ x ∈ e.source, F χ x ∈ e.source) ∧
      (∀ χ : H, ∀ x, e (F χ x) = fderiv ℂ (F χ) (Bers a) (e x)) ∧
      (∀ x ∈ e.source, ∀ y ∈ e.source, π x = π y ↔ ∃ χ : H, F χ x = y) := by
  classical
  obtain ⟨hfin, U, hU, hu⟩ := originalModuliStabilizer_local_orbit R hg hgenus hΓ hp a
  let := Fintype.ofFinite (H)
  obtain ⟨V, hVU, ho, hv⟩ := mem_nhds_iff.mp hU
  have hd := isOpen_range_bersCoordinates R hg hgenus hP hΓ hfree hp
  have hp' : Bers a ∈ V ∩ D := ⟨hv, a, rfl⟩
  obtain ⟨e, ha, hs, h0, he, he', _, hF, hdF⟩ :=
    FiniteAnalytic.exists_invariant_analytic_linearization F (V ∩ D) (ho.inter hd)
      (Bers a) hp' (originalModuliStabilizer_fixes R hg hgenus hΓ hp a)
      (fun χ x hx => analyticAt_originalModuliBersAction R hg hgenus hΓ hp χ x hx.2)
  refine ⟨e, ha, fun _ hx => (hs hx).2, h0, he, he', hF, hdF, ?_⟩
  intro x hx y hy
  refine ⟨hu _ (hVU (hs hx).1) _ (hVU (hs hy).1), ?_⟩
  rintro ⟨χ, rfl⟩
  exact originalModuliAmbientProjection_action R hg hgenus hΓ hp χ.val (hs hx).2

/-- In the new coordinates the projection is still an open quotient map. -/
theorem originalModuli_open_chart_quotient (e : OpenPartialHomeomorph E E)
    (he : e.source ⊆ D) :
    letI : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
    let L := π ∘ e.symm
    IsOpen (L '' e.target) ∧ IsOpenQuotientMap (fun x : e.target =>
      (⟨L x, mem_image_of_mem _ x.property⟩ : L '' e.target)) := by
  let : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
  apply QuotientGerm.open_image_quotient e.open_target
  intro x hx
  rw [← Filter.map_map, e.symm.map_nhds_eq hx]
  exact map_nhds_originalModuliAmbientProjection R hg hgenus hΓ hp _ (he (e.map_target hx))

end LowDimensionalTopology.Geometry.Teichmuller
