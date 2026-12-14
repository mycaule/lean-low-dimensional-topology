/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsSignedPeripheralMatrices
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices

/-! Choose the projective signs of a SPECIFIED coherent peripheral pair.
The supplied free basis, all three actual original cuffs and their full
clocks are retained.  The negative product trace follows from their actual
simple disjoint frontier geometry, not from a sign certificate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic Mobius Fuchsian DiscreteGroups

private theorem given_peripheral_positive_representative
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (ht : 4 < (Matrix.trace A.val) ^ 2) :
    ∃ B : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      0 < Matrix.trace B.val ∧ discCayleyMobius B = discCayleyMobius A := by
  by_cases h : 0 < Matrix.trace A.val
  · exact ⟨A, h, rfl⟩
  · refine ⟨-A, ?_, ?_⟩
    · rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg]
      nlinarith [le_of_not_gt h]
    · change cayleyMobius * realSLMobius (-A) * cayleyMobius⁻¹ = _
      rw [realSLMobius_neg]
      rfl

/-- The given coherent pair admits positive first and second traces and a
strictly negative product trace, without changing either projective basis
generator or any of the three original full cuff clocks. -/
theorem original_given_peripheral_pair_signs
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (K : Set X)
    (b : FreeGroupBasis (Fin 2) M.group)
    (D₀ A₀ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hD₀ : discCayleyMobius D₀ = (b 0).val)
    (hA₀ : discCayleyMobius A₀ = (b 1).val)
    (q : Fin 3 → OriginalClosedGeodesic M)
    (hq : ∀ i, Function.Injective ((q i).periodic.lift : AddCircle (1 : ℝ) → X))
    (hdistinct : Function.Injective (fun i => range (q i).curve))
    (hcensus : range (fun i => range (q i).curve) =
      {T | ∃ x ∈ frontier K, connectedComponentIn (frontier K) x = T})
    (ht : ∀ i, 4 < (Matrix.trace (![D₀, A₀, (A₀ * D₀)⁻¹] i).val) ^ 2)
    (hcov : ∀ i, LiZhongQC.Covers M.halfPlaneCover (![D₀, A₀, (A₀ * D₀)⁻¹] i) (q i).toLoop) :
    ∃ D A : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      discCayleyMobius D = (b 0).val ∧ discCayleyMobius A = (b 1).val ∧
      realSLMobius D = realSLMobius D₀ ∧ realSLMobius A = realSLMobius A₀ ∧
      0 < Matrix.trace D.val ∧ 0 < Matrix.trace A.val ∧ Matrix.trace (A * D).val < 0 ∧
      ∀ i : Fin 3,
        (∀ u : ℍ, M.halfPlaneCover ((![D, A, (A * D)⁻¹] i) • u) = M.halfPlaneCover u) ∧
        4 < (Matrix.trace (![D, A, (A * D)⁻¹] i).val) ^ 2 ∧
        LiZhongQC.Covers M.halfPlaneCover (![D, A, (A * D)⁻¹] i) (q i).toLoop := by
  obtain ⟨D, htrD, hDD₀⟩ := given_peripheral_positive_representative D₀ (ht 0)
  obtain ⟨A, htrA, hAA₀⟩ := given_peripheral_positive_representative A₀ (ht 1)
  have hD : discCayleyMobius D = (b 0).val := hDD₀.trans hD₀
  have hA : discCayleyMobius A = (b 1).val := hAA₀.trans hA₀
  have hword (i : Fin 3) : discCayleyMobius (![D, A, (A * D)⁻¹] i) =
      discCayleyMobius (![D₀, A₀, (A₀ * D₀)⁻¹] i) := by
    fin_cases i
    · exact hDD₀
    · exact hAA₀
    · change originalDiscPeriodHom (A * D)⁻¹ = originalDiscPeriodHom (A₀ * D₀)⁻¹
      rw [map_inv, map_mul, map_inv, map_mul]
      change (discCayleyMobius A * discCayleyMobius D)⁻¹ = _
      rw [hAA₀, hDD₀]
      rfl
  have hg (i : Fin 3) : ∃ (hC : realSLMobius (![D, A, (A * D)⁻¹] i) ≠ 1)
      (htC : 4 < (Matrix.trace (![D, A, (A * D)⁻¹] i).val) ^ 2),
      (∀ u : ℍ, M.halfPlaneCover ((![D, A, (A * D)⁻¹] i) • u) = M.halfPlaneCover u) ∧
      LiZhongQC.Covers M.halfPlaneCover (![D, A, (A * D)⁻¹] i) (q i).toLoop := by
    let C₀ := ![D₀, A₀, (A₀ * D₀)⁻¹] i
    let C := ![D, A, (A * D)⁻¹] i
    have hC₀ : realSLMobius C₀ ≠ 1 := by
      intro he
      have hs := hSL_trace_sq_of_projection_one C₀ he
      have hh := ht i
      linarith
    have hreal : realSLMobius C = realSLMobius C₀ := (discCayleyMobius_eq_iff C C₀).mp (hword i)
    have hh : MobiusHyperbolic (realSLMobius C) :=
      hreal.symm ▸ ((realSLMobius_hyperbolic_iff C₀ hC₀).mpr (ht i))
    have hC : realSLMobius C ≠ 1 := hh.1.1
    have htC : 4 < (Matrix.trace C.val) ^ 2 := (realSLMobius_hyperbolic_iff C hC).mp hh
    have hmem : discCayleyMobius C ∈ M.group := by
      fin_cases i
      · exact hD ▸ (b 0).property
      · exact hA ▸ (b 1).property
      · change originalDiscPeriodHom (A * D)⁻¹ ∈ M.group
        rw [map_inv, map_mul]
        change (discCayleyMobius A * discCayleyMobius D)⁻¹ ∈ M.group
        rw [hA, hD]
        exact M.group.inv_mem (M.group.mul_mem (b 1).property (b 0).property)
    exact ⟨hC, htC, (M.cayley_conjugate_mem_group_iff_deck C).mp hmem,
      covers_of_disc_period_eq C₀ C (hword i).symm (q i).toLoop (hcov i)⟩
  choose hC htC hdeck hcov' using hg
  have hcomponents (i : Fin 3) : ∃ x, range (q i).curve = connectedComponentIn (frontier K) x := by
    have hm : range (q i).curve ∈ range (fun j => range (q j).curve) := mem_range_self i
    rw [hcensus] at hm
    obtain ⟨x, _hx, he⟩ := hm
    exact ⟨x, he.symm⟩
  choose x hx using hcomponents
  have hdis (i j : Fin 3) (hij : i ≠ j) :
      (hHyperbolicAxis (![D, A, (A * D)⁻¹] i) (hC i) (htC i)).HDisjoint
        (hHyperbolicAxis (![D, A, (A * D)⁻¹] j) (hC j) (htC j)) :=
    (q i).axes_hDisjoint_of_distinct_frontier_components (q j) K (x i) (x j) (hx i) (hx j)
      (fun h => hij (hdistinct h)) _ _ (hdeck i) (hdeck j) (hC i) (hC j) (htC i) (htC j)
      (hcov' i) (hcov' j)
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  have hs (i : Fin 3) : IsSimple (Γ.map realSLMobius) (realSLMobius (![D, A, (A * D)⁻¹] i)) :=
    (q i).isSimple_of_covers_of_circle_injective hp (hq i) _
      ((hΓ _).mpr (hdeck i)) (hC i) (htC i) (hcov' i)
  have hneg := pantsPeripheral_product_trace_negative (Γ.map realSLMobius)
    (M.ellipticFree_projective_uniformization hp) D A (hC 0) (hC 1) (hC 2)
    (htC 0) (htC 1) (htC 2) (hs 0) (hs 1) (hs 2)
    (hdis 0 1 (by decide)) (hdis 1 2 (by decide)) htrD htrA
  exact ⟨D, A, hD, hA, (discCayleyMobius_eq_iff D D₀).mp hDD₀,
    (discCayleyMobius_eq_iff A A₀).mp hAA₀, htrD, htrA, hneg,
    fun i => ⟨hdeck i, htC i, hcov' i⟩⟩

end LowDimensionalTopology.Geometry.Surfaces
