/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticGermInvariantEquiv
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalModuliGermDescent
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalModuliStabilizerBall

/-! Original moduli germs as fixed rings in the ordinary vector-space germs. -/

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

open QuotientGerm Metric

variable (a : TeichmullerSpace.{0,0} R)
local notation "H" => MulAction.stabilizer (MappingClassGroup R) a
local notation "F" => MonoidHom.comp ρ (Subgroup.subtype H)

theorem originalModuliStabilizer_fixes (χ : H) : F χ (Bers a) = Bers a := by
  exact (originalModuliBersAction_apply R hg hgenus hΓ hp χ.val a).trans
    (congrArg Bers (MulAction.mem_stabilizer_iff.mp χ.property))

theorem originalModuliStabilizer_analytic (χ : H) : AnalyticAt ℂ (F χ) (Bers a) :=
  analyticAt_originalModuliBersAction R hg hgenus hΓ hp χ.val _ ⟨a, rfl⟩

/-- The actual action on analytic germs by pullback along inverse marking changes. -/
@[instance_reducible] def originalModuliStabilizerGermAction :
    MulSemiringAction H (analyticGerms (Bers a)) :=
  germAction F (Bers a) (originalModuliStabilizer_fixes R hg hgenus hΓ hp a)
    (originalModuliStabilizer_analytic R hg hgenus hΓ hp a)

/-- The local orbit relation at the actual Bers lift. -/
theorem originalModuliStabilizer_local_orbit :
    Finite H ∧ ∃ U ∈ 𝓝 (Bers a), ∀ x ∈ U, ∀ y ∈ U, π x = π y → ∃ χ : H, F χ x = y := by
  let mt := fromQCMetricSpace R hg hgenus hP
  let : MetricSpace (TeichmullerSpace.{0,0} R) := mt
  let : TopologicalSpace (TeichmullerSpace.{0,0} R) :=
    mt.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  obtain ⟨r, hr, hf, hb⟩ := exists_originalModuli_stabilizer_ball R hg hgenus a
  have ho : Topology.IsOpenEmbedding Bers :=
    (isOpen_range_bersCoordinates R hg hgenus hP hΓ hfree hp).isOpenEmbedding_subtypeVal.comp
      (fromQCBersCoordinateHomeomorph R hg hgenus hP hΓ hfree hp).isOpenEmbedding
  refine ⟨hf.to_subtype, Bers '' ball a r, ho.image_mem_nhds.mpr (ball_mem_nhds a hr), ?_⟩
  rintro _ ⟨b, hb', rfl⟩ _ ⟨c, hc', rfl⟩ he
  rw [originalModuliAmbientProjection_bers, originalModuliAmbientProjection_bers] at he
  obtain ⟨χ, hχ⟩ := (hb b hb' c hc').mp he
  exact ⟨χ, (originalModuliBersAction_apply R hg hgenus hΓ hp χ.val b).trans
    (congrArg Bers hχ)⟩

/-- An isomorphism of the original point-germ ring with the invariant
analytic germs for the actual finite stabilizer. -/
def originalModuliHolomorphicGermRingEquivFixed :
    letI : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
    letI := originalModuliStabilizerGermAction R hg hgenus hΓ hp a
    originalModuliHolomorphicGermRing R hg hgenus hΓ hp (π (Bers a)) ≃+*
      FixedPoints.subring (analyticGerms (Bers a)) H := by
  letI : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
  have hs := originalModuliStabilizer_local_orbit R hg hgenus hΓ hp a
  letI := hs.1
  have hz : Bers a ∈ D := ⟨a, rfl⟩
  refine equivFixedGerms F (Bers a) (originalModuliStabilizer_fixes R hg hgenus hΓ hp a)
    (originalModuliStabilizer_analytic R hg hgenus hΓ hp a) π (π (Bers a))
    (originalModuliNearHolomorphicRing R hg hgenus hΓ hp (π (Bers a)))
    (fun f => mem_originalModuliNearHolomorphicRing_iff R hg hgenus hΓ hp f hz)
    (map_nhds_originalModuliAmbientProjection R hg hgenus hΓ hp _ hz) ?_ hs.2
  intro χ
  filter_upwards [(isOpen_range_bersCoordinates R hg hgenus hP hΓ hfree hp).mem_nhds hz] with w hw
  exact (originalModuliAmbientProjection_action R hg hgenus hΓ hp χ.val hw).symm

end LowDimensionalTopology.Geometry.Teichmuller
