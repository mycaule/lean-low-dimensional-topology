/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalModuliBersAction
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalModuliGermProof

/-! Testing holomorphic germs at one lift and descent on the Bers domain. -/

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

theorem originalModuliAmbientProjection_bers (a : TeichmullerSpace.{0,0} R) :
    π (Bers a) = toCompactGenusModuli R hgenus a := by
  rw [originalModuliAmbientProjection_of_mem R hg hgenus hΓ hp _ ⟨a, rfl⟩]
  exact congrArg (toCompactGenusModuli R hgenus) ((B).symm_apply_apply a)

theorem originalModuliAmbientProjection_fiber {z w : E} (hz : z ∈ D) (hw : w ∈ D) :
    π z = π w ↔ ∃ χ : MappingClassGroup R, ρ χ z = w := by
  obtain ⟨a, rfl⟩ := hz
  obtain ⟨b, rfl⟩ := hw
  rw [originalModuliAmbientProjection_bers, originalModuliAmbientProjection_bers,
    toCompactGenusModuli_eq_iff_exists_mappingClass hgenus]
  simp only [originalModuliBersAction_apply,
    (bersCoordinates_injective R hg hgenus hP hΓ hfree hp).eq_iff]

theorem originalModuliAmbientProjection_action (χ : MappingClassGroup R) {z : E} (hz : z ∈ D) :
    π z = π (ρ χ z) := by
  exact (originalModuliAmbientProjection_fiber R hg hgenus hΓ hp hz
    (originalModuliBersAction_mem R hg hgenus hΓ hp χ z hz)).mpr ⟨χ, rfl⟩

/-- Analyticity of the pullback is independent of the chosen lift. -/
theorem analyticAt_originalModuliPullback_of_sameFiber (f : Q → ℂ) {z w : E}
    (hz : z ∈ D) (hw : w ∈ D) (he : π z = π w) (hf : AnalyticAt ℂ (f ∘ π) z) :
    AnalyticAt ℂ (f ∘ π) w := by
  obtain ⟨χ, hχ⟩ := (originalModuliAmbientProjection_fiber R hg hgenus hΓ hp hw hz).mp he.symm
  have ha := analyticAt_originalModuliBersAction R hg hgenus hΓ hp χ w hw
  rw [← hχ] at hf
  apply (hf.comp ha).congr
  filter_upwards [(isOpen_range_bersCoordinates R hg hgenus hP hΓ hfree hp).mem_nhds hw]
    with v hv
  exact congrArg f (originalModuliAmbientProjection_action R hg hgenus hΓ hp χ hv).symm

/-- The original neighborhood test for representatives is equivalent to
analyticity at any single Bers lift. In particular no local normality or
orbifold presentation is assumed in this criterion. -/
theorem mem_originalModuliNearHolomorphicRing_iff (f : Q → ℂ) {z : E} (hz : z ∈ D) :
    f ∈ originalModuliNearHolomorphicRing R hg hgenus hΓ hp (π z) ↔
      AnalyticAt ℂ (f ∘ π) z := by
  let : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
  constructor
  · rintro ⟨_, _, h, hf⟩
    exact hf z hz h
  intro hf
  have h : ∀ᶠ m in 𝓝 (π z), ∀ w ∈ D, π w = m → AnalyticAt ℂ (f ∘ π) w := by
    rw [← map_nhds_originalModuliAmbientProjection R hg hgenus hΓ hp z hz, eventually_map]
    filter_upwards [hf.eventually_analyticAt,
      (isOpen_range_bersCoordinates R hg hgenus hP hΓ hfree hp).mem_nhds hz] with v hv hv'
    exact fun w hw he => analyticAt_originalModuliPullback_of_sameFiber R hg hgenus hΓ hp
      f hv' hw he.symm hv
  obtain ⟨U, hs, ho, hm⟩ := mem_nhds_iff.mp h
  exact ⟨U, ho, hm, fun w hw hw' => hs hw' w hw rfl⟩

end LowDimensionalTopology.Geometry.Teichmuller
