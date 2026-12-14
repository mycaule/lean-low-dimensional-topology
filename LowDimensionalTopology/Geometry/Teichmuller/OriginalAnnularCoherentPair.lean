/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.PrescribedOriginalAnnularRigidity
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PantsPeripheralBasisPermutations
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices

/-! The literal two annular peripheral words form the actual free basis.
Their inverse product has exactly the third raw peripheral action and
therefore covers the SAME complete original third cuff clock. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Hyperbolic

open Surfaces Mobius Fuchsian DiscreteGroups

variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
    (hin : 1 + r < x) (hout : x + r < E)
local notation "G" => HalfPlaneFuchsianGroup.cayleyData
  (annularPairReflectionHalfPlaneData E r x hE hr hin hout)
local notation "M" => threeBoundaryQuotientModel G
  (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
local notation "A" => annularPeripheralMatrix E r x (zero_lt_one.trans hE) hr

/-- The same literal first two annular generators and their inverse
product are a coherent free basis with the actual original raw cuff clocks. -/
theorem annular_original_coherent_peripheral_pair
    (q : Fin 3 → OriginalClosedGeodesic M)
    (hcov : ∀ i, LiZhongQC.Covers (M).halfPlaneCover (A i) (q i).toLoop) :
    ∃ b : FreeGroupBasis (Fin 2) (M).group,
      discCayleyMobius (A 0) = (b 0).val ∧ discCayleyMobius (A 1) = (b 1).val ∧
      ∀ i : Fin 3,
        let C := ![A 0, A 1, (A 1 * A 0)⁻¹] i
        discCayleyMobius C = discCayleyMobius (A i) ∧
        (∀ u : ℍ, (M).halfPlaneCover (C • u) = (M).halfPlaneCover u) ∧
        4 < (Matrix.trace C.val) ^ 2 ∧
        LiZhongQC.Covers (M).halfPlaneCover C (q i).toLoop := by
  let e := annularPairReflectionDiscFreeEquiv E r x hE hr hin hout
  let b : FreeGroupBasis (Fin 2) (M).group := FreeGroupBasis.ofRepr e.symm
  have hword (i : Fin 3) : discCayleyMobius (A i) = (pantsBasisPeripheralWord b i).val := by
    fin_cases i
    · exact annularPeripheralMatrix_disc E r x hE hr hin hout 0
    · exact annularPeripheralMatrix_disc E r x hE hr hin hout 1
    · have h := annularPeripheralMatrix_disc E r x hE hr hin hout 2
      change discCayleyMobius (A 2) = (e ((FreeGroup.of (1 : Fin 2) * FreeGroup.of 0)⁻¹)).val at h
      change discCayleyMobius (A 2) = ((e (FreeGroup.of (1 : Fin 2)) * e (FreeGroup.of 0))⁻¹).val
      simpa only [map_inv, map_mul] using h
  have hD : discCayleyMobius (A 0) = (b 0).val := hword 0
  have hA : discCayleyMobius (A 1) = (b 1).val := hword 1
  have hpair (i : Fin 3) : discCayleyMobius (![A 0, A 1, (A 1 * A 0)⁻¹] i) =
      discCayleyMobius (A i) := by
    fin_cases i
    · rfl
    · rfl
    · change originalDiscPeriodHom (A 1 * A 0)⁻¹ = _
      rw [map_inv, map_mul]
      change (discCayleyMobius (A 1) * discCayleyMobius (A 0))⁻¹ = _
      rw [hD, hA, hword]
      rfl
  refine ⟨b, hD, hA, ?_⟩
  intro i
  let C := ![A 0, A 1, (A 1 * A 0)⁻¹] i
  have hh : MobiusHyperbolic (realSLMobius (A i)) :=
    annularPeripheralMatrix_hyperbolic E r x hE hr hin hout i
  have hreal : realSLMobius C = realSLMobius (A i) :=
    (discCayleyMobius_eq_iff C (A i)).mp (hpair i)
  have hhC : MobiusHyperbolic (realSLMobius C) := hreal.symm ▸ hh
  have hC : realSLMobius C ≠ 1 := hhC.1.1
  have htC : 4 < (Matrix.trace C.val) ^ 2 := (realSLMobius_hyperbolic_iff C hC).mp hhC
  have hmem : discCayleyMobius C ∈ (M).group := by
    rw [hpair i, hword i]
    exact (pantsBasisPeripheralWord b i).property
  exact ⟨hpair i, ((M).cayley_conjugate_mem_group_iff_deck C).mp hmem, htC,
    covers_of_disc_period_eq (A i) C (hpair i).symm (q i).toLoop (hcov i)⟩

end LowDimensionalTopology.Geometry.Hyperbolic
