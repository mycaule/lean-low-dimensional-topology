/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalModuliTopologyProof
public import LowDimensionalTopology.Geometry.Teichmuller.QCModularGammaAction
public import LowDimensionalTopology.Geometry.Teichmuller.NativeGammaHolomorphicCoordinates

/-! The mapping class group in the original ambient Bers coordinates. -/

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
local notation "GC" => gammaBersCoordinates R hg hgenus hΓ hfree hp
local notation "D" => Set.range Bers
local notation "B" => (Equiv.ofInjective Bers (bersCoordinates_injective R hg hgenus hP hΓ hfree hp))

/-- Extend by the identity outside the chart image. Only its values inside the
Bers domain are used for analysis. -/
def originalModuliBersAction : MappingClassGroup R →* Equiv.Perm E := by
  classical
  exact (Equiv.Perm.extendDomainHom B).comp (MulAction.toPermHom _ _)

local notation "ρ" => originalModuliBersAction R hg hgenus hΓ hp

theorem originalModuliBersAction_apply (χ : MappingClassGroup R)
    (a : TeichmullerSpace.{0,0} R) :
    ρ χ (Bers a) = Bers (χ • a) := by
  classical
  exact Equiv.Perm.extendDomain_apply_image (MulAction.toPermHom _ _ χ) B a

theorem originalModuliBersAction_mem (χ : MappingClassGroup R) (z : E) (hz : z ∈ D) :
    ρ χ z ∈ D := by
  obtain ⟨a, rfl⟩ := hz
  exact ⟨χ • a, (originalModuliBersAction_apply R hg hgenus hΓ hp χ a).symm⟩

theorem analyticAt_originalModuliBersAction (χ : MappingClassGroup R) (z : E)
    (hz : z ∈ D) : AnalyticAt ℂ (ρ χ) z := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := gammaQCMetricSpace R hg hgenus hΓ hfree hp
  let := gammaBersChartedSpace R hg hgenus hΓ hfree hp
  let σ := MappingClassGroup.toQCModular R χ
  let F := gammaModularRepresentation R hg hgenus hΓ hp σ
  let L := gammaEquiv R hg hgenus hP hΓ hfree hp
  have hχ (a : TeichmullerSpace.{0,0} R) : F (L a) = L (χ • a) := by
    let J := sourceGammaEquiv R hg hgenus hP hΓ hfree hp
    apply J.injective
    rw [gammaModularRepresentation_source R hg hgenus hΓ hp]
    change σ • J (J.symm (toSource R a)) = J (J.symm (toSource R (χ • a)))
    rw [J.apply_symm_apply, J.apply_symm_apply, toSource_smul]
  have hL (a : TeichmullerSpace.{0,0} R) : GC (L a) = Bers a :=
    congrArg Bers (L.symm_apply_apply a)
  obtain ⟨a, rfl⟩ := hz
  have hc := (gammaModularRepresentation_biholomorphic_isometry R hg hgenus hΓ hp σ).1.1
  have hf := (contMDiffAt_iff.mp (hc (L a))).2
  rw [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ] at hf
  rw [← hL a]
  apply hf.analyticAt.congr
  change (GC ∘ F ∘ (extChartAt 𝓘(ℂ, E) (L a)).symm) =ᶠ[𝓝 (GC (L a))] (ρ χ)
  rw [hL]
  filter_upwards [(isOpen_range_bersCoordinates R hg hgenus hP hΓ hfree hp).mem_nhds
    (show Bers a ∈ D from ⟨a, rfl⟩)] with y hy
  obtain ⟨b, rfl⟩ := hy
  change GC (F ((extChartAt 𝓘(ℂ, E) (L a)).symm (Bers b))) = ρ χ (Bers b)
  have hinv : (extChartAt 𝓘(ℂ, E) (L a)).symm (Bers b) = L b := by
    rw [← hL b]
    exact extChartAt_to_inv (I := 𝓘(ℂ, E)) (L b)
  rw [hinv, hχ, hL, originalModuliBersAction_apply]

end LowDimensionalTopology.Geometry.Teichmuller
