/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalModuliFixedGerms
public import LowDimensionalTopology.Geometry.Teichmuller.FiniteFixedRingNoetherian

/-! The moduli germ ring has exactly the dimension of the ordinary analytic germ ring. -/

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

open QuotientGerm

/-- Neither smoothness of the quotient nor a Noetherian hypothesis is
needed to compare Krull dimensions through the finite stabilizer. -/
theorem originalModuliHolomorphicGermRing_krullDim
    (a : TeichmullerSpace.{0,0} R) :
    letI : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
    ringKrullDim (originalModuliHolomorphicGermRing R hg hgenus hΓ hp (π (Bers a))) =
      ringKrullDim (analyticGerms (Bers a)) := by
  let : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
  let := (originalModuliStabilizer_local_orbit R hg hgenus hΓ hp a).1
  let := originalModuliStabilizerGermAction R hg hgenus hΓ hp a
  exact (ringKrullDim_eq_of_ringEquiv
    (originalModuliHolomorphicGermRingEquivFixed R hg hgenus hΓ hp a)).trans
      (finiteFixedRing_ringKrullDim _ _)

theorem originalModuliHolomorphicGermRing_normal_of_analyticGerms
    (a : TeichmullerSpace.{0,0} R)
    (h : IsIntegrallyClosed (analyticGerms (Bers a))) :
    letI : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
    IsIntegrallyClosed (originalModuliHolomorphicGermRing R hg hgenus hΓ hp (π (Bers a))) := by
  let : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
  let := originalModuliStabilizerGermAction R hg hgenus hΓ hp a
  let := fixedRing_isIntegrallyClosed (MulAction.stabilizer (MappingClassGroup R) a)
    (analyticGerms (Bers a))
  exact IsIntegrallyClosed.of_equiv
    (originalModuliHolomorphicGermRingEquivFixed R hg hgenus hΓ hp a).symm

/-- The order of any finite stabilizer is a unit via constant germs. -/
theorem analyticGerms_isUnit_natCard {H : Type*} [Finite H] [Nonempty H]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (z : Y) :
    IsUnit (Nat.card H : analyticGerms z) := by
  let c := (Germ.coeRingHom (R := ℂ) (𝓝 z)).comp (Pi.constRingHom Y ℂ)
  let k := c.codRestrict (analyticGerms z) (fun a =>
    Subring.mem_map.mpr ⟨fun _ => a, analyticAt_const, rfl⟩)
  have hu : IsUnit (Nat.card H : ℂ) := isUnit_iff_ne_zero.mpr
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  simpa only [map_natCast] using hu.map k

theorem originalModuliHolomorphicGermRing_noetherian_of_analyticGerms
    (a : TeichmullerSpace.{0,0} R)
    (h : IsNoetherianRing (analyticGerms (Bers a))) :
    letI : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
    IsNoetherianRing (originalModuliHolomorphicGermRing R hg hgenus hΓ hp (π (Bers a))) := by
  let : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
  let := (originalModuliStabilizer_local_orbit R hg hgenus hΓ hp a).1
  let := originalModuliStabilizerGermAction R hg hgenus hΓ hp a
  let := finiteFixedRing_isNoetherian (MulAction.stabilizer (MappingClassGroup R) a)
    (analyticGerms (Bers a)) (analyticGerms_isUnit_natCard (Bers a))
  exact isNoetherianRing_of_ringEquiv _
    (originalModuliHolomorphicGermRingEquivFixed R hg hgenus hΓ hp a).symm

end LowDimensionalTopology.Geometry.Teichmuller
