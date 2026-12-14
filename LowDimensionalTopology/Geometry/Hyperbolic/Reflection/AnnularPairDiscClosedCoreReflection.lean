module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularPairDiscCoreAnticonformal

/-! The same annular quotient reflection on the closure of its actual core. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian Surfaces

variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "P" => annularPairReflectionHalfPlaneData E r x hE hr hin hout
local notation "D" => HalfPlaneFuchsianGroup.cayleyData P
local notation "hNE" => annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
local notation "C" => threeBoundaryOpenCore D hNE
local notation "J" => annularPairDiscQuotientReflection E r x hE hr hin hout

/-- Preservation of the open core extends to its closure by continuity of
the same global quotient homeomorphism and its inverse. -/
theorem annularPairDiscQuotientReflection_preserves_closedCore :
    J '' closure C = closure C := by
  rw [(J).image_closure,
    annularPairDiscQuotientReflection_preserves_originalCore E r x hE hr hin hout]

/-- Restriction of the existing global reflection to the actual closed core. -/
def annularPairDiscClosedCoreReflection : closure C ≃ₜ closure C :=
  ((J).image (closure C)).trans (Homeomorph.setCongr
    (annularPairDiscQuotientReflection_preserves_closedCore E r x hE hr hin hout))

/-- The closed restriction has order two because its open restriction does. -/
theorem annularPairDiscClosedCoreReflection_orderOf :
    orderOf (annularPairDiscClosedCoreReflection E r x hE hr hin hout) = 2 := by
  let Jbar := annularPairDiscClosedCoreReflection E r x hE hr hin hout
  let Jopen := annularPairDiscCoreReflection E r x hE hr hin hout
  change orderOf Jbar = 2
  apply orderOf_eq_prime
  · apply Homeomorph.ext
    intro q
    apply Subtype.ext
    change J (J q.val) = q.val
    exact annularPairDiscQuotientReflection_involutive E r x hE hr hin hout q.val
  · intro h
    have ho : Jopen = 1 := by
      apply Homeomorph.ext
      intro q
      apply Subtype.ext
      have hp := congrArg (fun f : closure C ≃ₜ closure C =>
        (f ⟨q.val, subset_closure q.property⟩).val) h
      exact hp
    have htwo : orderOf Jopen = 2 :=
      annularPairDiscCoreReflection_orderOf E r x hE hr hin hout
    have hone : orderOf Jopen = 1 := by rw [ho, orderOf_one]
    exact (by decide : (1 : ℕ) ≠ 2) (hone.symm.trans htwo)

/-- Both restrictions are literally induced by the same global reflection. -/
theorem annularPairDiscClosedCoreReflection_agrees (p : C) :
    (annularPairDiscClosedCoreReflection E r x hE hr hin hout
      ⟨p.val, subset_closure p.property⟩).val =
      (annularPairDiscCoreReflection E r x hE hr hin hout p).val := rfl

/-- Its fixed points project to exactly the globally fixed points in the
actual closed core. -/
theorem annularPairDiscClosedCoreReflection_fixedImage :
    (Subtype.val : closure C → MobiusDomainQuotient (D).domain) ''
      {q | annularPairDiscClosedCoreReflection E r x hE hr hin hout q = q} =
      {q | q ∈ closure C ∧ J q = q} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.property, congrArg Subtype.val hp⟩
  · rintro ⟨hq, hJq⟩
    exact ⟨⟨q, hq⟩, Subtype.ext hJq, rfl⟩

end LowDimensionalTopology.Geometry.Hyperbolic
