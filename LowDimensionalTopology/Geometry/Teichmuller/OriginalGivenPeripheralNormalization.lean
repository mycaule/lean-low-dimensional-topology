/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentInversePeriods
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicSLCoordinate
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSLCoordinateModel
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.PantsPeripheralNormalizedFrame
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices

/-!
# Normalize a specified coherent original peripheral pair

The supplied pair and its actual full-period cuffs are retained.  The only
direction change is a simultaneous inversion, recorded in the conclusion.
No new unrelated source or target pants basis is chosen.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic Mobius Fuchsian DiscreteGroups DiscreteGroups.Action

/-- A specified signed coherent pair has a genuine normalized covering
model with the SAME full labelled original cuff traces and BV lengths.
The original pair is retained up to the recorded simultaneous inversion. -/
theorem original_given_peripheral_pair_normalization
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (b₀ : FreeGroupBasis (Fin 2) M.group)
    (D₀ A₀ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hD₀ : discCayleyMobius D₀ = (b₀ 0).val)
    (hA₀ : discCayleyMobius A₀ = (b₀ 1).val)
    (htrD₀ : 0 < Matrix.trace D₀.val) (htrA₀ : 0 < Matrix.trace A₀.val)
    (hprod₀ : Matrix.trace (A₀ * D₀).val < 0)
    (q : Fin 3 → OriginalClosedGeodesic M)
    (hq : ∀ i, Function.Injective ((q i).periodic.lift : AddCircle (1 : ℝ) → X))
    (hdeck : ∀ i u, M.halfPlaneCover ((![D₀, A₀, (A₀ * D₀)⁻¹] i) • u) = M.halfPlaneCover u)
    (ht : ∀ i, 4 < (Matrix.trace (![D₀, A₀, (A₀ * D₀)⁻¹] i).val) ^ 2)
    (hcov : ∀ i, LiZhongQC.Covers M.halfPlaneCover (![D₀, A₀, (A₀ * D₀)⁻¹] i) (q i).toLoop) :
    ∃ (U : Matrix.SpecialLinearGroup (Fin 2) ℝ) (N : HyperbolicSurfaceModel R)
      (κ : ℝ) (hκ : 1 < κ) (A' : Matrix.SpecialLinearGroup (Fin 2) ℝ),
      let D' := pantsPositiveDiagonal κ (by linarith)
      (∀ u : ℍ, N.halfPlaneCover u = M.halfPlaneCover (U⁻¹ • u)) ∧
      N.group = Actions.subgroupConjugate (discCayleyMobius U) M.group ∧
      ((U * D₀ * U⁻¹ = D' ∧ A' = U * A₀ * U⁻¹) ∨
        (U * D₀⁻¹ * U⁻¹ = D' ∧ A' = U * A₀⁻¹ * U⁻¹)) ∧
      A' 0 0 + A' 0 1 = A' 1 0 + A' 1 1 ∧ 1 < A' 1 0 + A' 1 1 ∧
      0 < A' 1 0 ∧ 0 < -(A' 0 1) / A' 1 0 ∧ -(A' 0 1) / A' 1 0 < 1 ∧
      0 < Matrix.trace A'.val ∧ Matrix.trace (A' * D').val < 0 ∧
      ∃ b : FreeGroupBasis (Fin 2) N.group,
        discCayleyMobius D' = (b 0).val ∧ discCayleyMobius A' = (b 1).val ∧
        ∃ r : Fin 3 → OriginalClosedGeodesic N,
          ∀ i : Fin 3,
            let C := ![D', A', (A' * D')⁻¹] i
            range (r i).curve = range (q i).curve ∧ (r i).length = (q i).length ∧
            Function.Injective ((r i).periodic.lift : AddCircle (1 : ℝ) → X) ∧
            (∀ u : ℍ, N.halfPlaneCover (C • u) = N.halfPlaneCover u) ∧
            4 < (Matrix.trace C.val) ^ 2 ∧ LiZhongQC.Covers N.halfPlaneCover C (r i).toLoop := by
  obtain ⟨U, κ, hκ, A', hframe, hrow, hattr, hc, hrootpos, hrootlt, htrA', hprod'⟩ :=
    pantsPeripheral_exists_normalized_frame D₀ A₀ htrD₀ (ht 0) htrA₀ (ht 1) hprod₀
  let D' := pantsPositiveDiagonal κ (by linarith)
  have hwork : ∃ (b : FreeGroupBasis (Fin 2) M.group)
      (D A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (r : Fin 3 → OriginalClosedGeodesic M),
      discCayleyMobius D = (b 0).val ∧ discCayleyMobius A = (b 1).val ∧
      U * D * U⁻¹ = D' ∧ A' = U * A * U⁻¹ ∧
      ∀ i : Fin 3,
        range (r i).curve = range (q i).curve ∧ (r i).length = (q i).length ∧
        Function.Injective ((r i).periodic.lift : AddCircle (1 : ℝ) → X) ∧
        (∀ u : ℍ, M.halfPlaneCover ((![D, A, (A * D)⁻¹] i) • u) = M.halfPlaneCover u) ∧
        4 < (Matrix.trace (![D, A, (A * D)⁻¹] i).val) ^ 2 ∧
        LiZhongQC.Covers M.halfPlaneCover (![D, A, (A * D)⁻¹] i) (r i).toLoop := by
    rcases hframe with ⟨hUD, hUA⟩ | ⟨hUD, hUA⟩
    · exact ⟨b₀, D₀, A₀, q, hD₀, hA₀, hUD, hUA,
        fun i => ⟨rfl, rfl, hq i, hdeck i, ht i, hcov i⟩⟩
    · obtain ⟨hDi, hAi, r₁, hr₁⟩ :=
        originalPants_coherent_inverse_periods M b₀ D₀ A₀ hD₀ hA₀ q hq ht hcov
      exact ⟨pantsPeripheralInverseBasis b₀, D₀⁻¹, A₀⁻¹, r₁, hDi, hAi, hUD, hUA, hr₁⟩
  obtain ⟨b, D, A, r, hD, hA, hUD, hUA, hr⟩ := hwork
  obtain ⟨N, hcover, hgroup⟩ := M.exists_adjusted_halfPlane_model U
  let J : M.group ≃* N.group :=
    (Actions.subgroupConjugateEquivalence (discCayleyMobius U) M.group).trans
      (MulEquiv.subgroupCongr hgroup.symm)
  let bN := b.map J
  have hconj (C : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
      discCayleyMobius U * discCayleyMobius C * (discCayleyMobius U)⁻¹ =
        discCayleyMobius (U * C * U⁻¹) := by
    change _ = originalDiscPeriodHom (U * C * U⁻¹)
    rw [map_mul, map_mul, map_inv]
    rfl
  have hbD : discCayleyMobius D' = (bN 0).val := by
    change _ = discCayleyMobius U * (b 0).val * (discCayleyMobius U)⁻¹
    rw [← hD, hconj, hUD]
  have hbA : discCayleyMobius A' = (bN 1).val := by
    change _ = discCayleyMobius U * (b 1).val * (discCayleyMobius U)⁻¹
    rw [← hA, hconj, ← hUA]
  have hword (i : Fin 3) : ![D', A', (A' * D')⁻¹] i =
      U * (![D, A, (A * D)⁻¹] i) * U⁻¹ := by
    fin_cases i
    · exact hUD.symm
    · exact hUA
    · change (A' * D')⁻¹ = U * (A * D)⁻¹ * U⁻¹
      rw [hUA, ← hUD]
      group
  have hnew (i : Fin 3) : ∃ q' : OriginalClosedGeodesic N,
      range q'.curve = range (q i).curve ∧ q'.length = (q i).length ∧
      Function.Injective (q'.periodic.lift : AddCircle (1 : ℝ) → X) ∧
      (∀ u : ℍ, N.halfPlaneCover ((![D', A', (A' * D')⁻¹] i) • u) = N.halfPlaneCover u) ∧
      4 < (Matrix.trace (![D', A', (A' * D')⁻¹] i).val) ^ 2 ∧
      LiZhongQC.Covers N.halfPlaneCover (![D', A', (A' * D')⁻¹] i) q'.toLoop := by
    let C := ![D, A, (A * D)⁻¹] i
    have hC : realSLMobius C ≠ 1 := by
      intro he
      have hh := hSL_trace_sq_of_projection_one C he
      have hh' := (hr i).2.2.2.2.1
      linarith
    obtain ⟨q', hq', hcov', htrace', hlen'⟩ := (r i).exists_SL_coordinate_period
      (hr i).2.2.1 N U hcover C (hr i).2.2.2.1 hC (hr i).2.2.2.2.1 (hr i).2.2.2.2.2
    have hdeck' (u : ℍ) :
        N.halfPlaneCover ((![D', A', (A' * D')⁻¹] i) • u) = N.halfPlaneCover u := by
      rw [hword i, hcover, hcover]
      simp only [mul_smul, inv_smul_smul]
      exact (hr i).2.2.2.1 (U⁻¹ • u)
    have ht' : 4 < (Matrix.trace (![D', A', (A' * D')⁻¹] i).val) ^ 2 := by
      rw [hword i, hSL_trace_conjugation]
      exact (hr i).2.2.2.2.1
    refine ⟨q', htrace'.trans (hr i).1, hlen'.trans (hr i).2.1, hq', hdeck', ht', ?_⟩
    rw [hword i]
    exact hcov'
  choose q' hq' using hnew
  exact ⟨U, N, κ, hκ, A', hcover, hgroup, hframe, hrow, hattr, hc, hrootpos,
    hrootlt, htrA', hprod', bN, hbD, hbA, q', hq'⟩

end LowDimensionalTopology.Geometry.Surfaces
