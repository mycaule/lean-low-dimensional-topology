/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsSignedPeripheralMatrices
public import LowDimensionalTopology.Geometry.Surfaces.Topology.PantsPeripheralInverseBasis
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian

/-- Simultaneously reversing the two actual primitive directions preserves
all three original labeled cuff traces and full BV lengths. The new third
matrix is literally DA, obtained by a true original deck conjugation of AD. -/
theorem originalPants_coherent_inverse_periods
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (b : FreeGroupBasis (Fin 2) M.group)
    (D A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hD : discCayleyMobius D = (b 0).val) (hA : discCayleyMobius A = (b 1).val)
    (q : Fin 3 → OriginalClosedGeodesic M)
    (hq : ∀ i, Function.Injective ((q i).periodic.lift : AddCircle (1 : ℝ) → X))
    (ht : ∀ i : Fin 3, 4 < (Matrix.trace (![D, A, (A * D)⁻¹] i).val) ^ 2)
    (hcov : ∀ i : Fin 3, LiZhongQC.Covers M.halfPlaneCover (![D, A, (A * D)⁻¹] i) (q i).toLoop) :
    discCayleyMobius D⁻¹ = (pantsPeripheralInverseBasis b 0).val ∧
    discCayleyMobius A⁻¹ = (pantsPeripheralInverseBasis b 1).val ∧
    ∃ r : Fin 3 → OriginalClosedGeodesic M,
      ∀ i : Fin 3,
        let C := ![D⁻¹, A⁻¹, (A⁻¹ * D⁻¹)⁻¹] i
        range (r i).curve = range (q i).curve ∧ (r i).length = (q i).length ∧
        Function.Injective ((r i).periodic.lift : AddCircle (1 : ℝ) → X) ∧
        (∀ w : ℍ, M.halfPlaneCover (C • w) = M.halfPlaneCover w) ∧
        4 < (Matrix.trace C.val) ^ 2 ∧ LiZhongQC.Covers M.halfPlaneCover C (r i).toLoop := by
  classical
  let b' := pantsPeripheralInverseBasis b
  have hDi : discCayleyMobius D⁻¹ = (b' 0).val := by
    change originalDiscPeriodHom D⁻¹ = _
    rw [map_inv]
    change (discCayleyMobius D)⁻¹ = _
    rw [hD]
    change ((b 0)⁻¹).val = (b' 0).val
    rw [pantsPeripheralInverseBasis_apply]
  have hAi : discCayleyMobius A⁻¹ = (b' 1).val := by
    change originalDiscPeriodHom A⁻¹ = _
    rw [map_inv]
    change (discCayleyMobius A)⁻¹ = _
    rw [hA]
    change ((b 1)⁻¹).val = (b' 1).val
    rw [pantsPeripheralInverseBasis_apply]
  have hword (E F : Matrix.SpecialLinearGroup (Fin 2) ℝ) (c : FreeGroupBasis (Fin 2) M.group)
      (hE : discCayleyMobius E = (c 0).val) (hF : discCayleyMobius F = (c 1).val) (i : Fin 3) :
      discCayleyMobius (![E, F, (F * E)⁻¹] i) = (pantsBasisPeripheralWord c i).val := by
    fin_cases i
    · exact hE
    · exact hF
    · change originalDiscPeriodHom (F * E)⁻¹ = _
      rw [map_inv, map_mul]
      change (discCayleyMobius F * discCayleyMobius E)⁻¹ = _
      rw [hE, hF]
      rfl
  have hconj (i : Fin 3) :
      (![1, 1, b 0] i) * pantsBasisPeripheralWord b i * (![1, 1, b 0] i)⁻¹ =
        (pantsBasisPeripheralWord b' i)⁻¹ := by
    fin_cases i
    · change 1 * b 0 * 1⁻¹ = (b' 0)⁻¹
      rw [pantsPeripheralInverseBasis_apply]
      group
    · change 1 * b 1 * 1⁻¹ = (b' 1)⁻¹
      rw [pantsPeripheralInverseBasis_apply]
      group
    · change b 0 * (b 1 * b 0)⁻¹ * (b 0)⁻¹ = ((b' 1 * b' 0)⁻¹)⁻¹
      rw [pantsPeripheralInverseBasis_apply, pantsPeripheralInverseBasis_apply]
      group
  have hchoose (i : Fin 3) : ∃ r : OriginalClosedGeodesic M,
      range r.curve = range (q i).curve ∧ r.length = (q i).length ∧
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) ∧
      (∀ w : ℍ, M.halfPlaneCover ((![D⁻¹, A⁻¹, (A⁻¹ * D⁻¹)⁻¹] i) • w) = M.halfPlaneCover w) ∧
      4 < (Matrix.trace (![D⁻¹, A⁻¹, (A⁻¹ * D⁻¹)⁻¹] i).val) ^ 2 ∧
      LiZhongQC.Covers M.halfPlaneCover (![D⁻¹, A⁻¹, (A⁻¹ * D⁻¹)⁻¹] i) r.toLoop := by
    let B := ![D, A, (A * D)⁻¹] i
    let C := ![D⁻¹, A⁻¹, (A⁻¹ * D⁻¹)⁻¹] i
    have hB : realSLMobius B ≠ 1 := by
      intro he
      have hs := hSL_trace_sq_of_projection_one B he
      have hh := ht i
      linarith
    obtain ⟨hhyper, hc⟩ := original_period_covers_conjugate_word_or_reverse M (q i) B C hB (ht i)
      (hcov i) (pantsBasisPeripheralWord b i) (pantsBasisPeripheralWord b' i) (![1, 1, b 0] i)
      (hword D A b hD hA i).symm (hword D⁻¹ A⁻¹ b' hDi hAi i) (Or.inr (hconj i))
    have hC : realSLMobius C ≠ 1 := hhyper.1.1
    have htC : 4 < (Matrix.trace C.val) ^ 2 := (realSLMobius_hyperbolic_iff C hC).mp hhyper
    have hdeck : ∀ w : ℍ, M.halfPlaneCover (C • w) = M.halfPlaneCover w := by
      apply (M.cayley_conjugate_mem_group_iff_deck C).mp
      change discCayleyMobius C ∈ M.group
      rw [hword D⁻¹ A⁻¹ b' hDi hAi i]
      exact (pantsBasisPeripheralWord b' i).property
    obtain ⟨r, hr, hrcov, htrace, hlen⟩ :=
      (q i).exists_oriented_full_period (hq i) C hdeck hC htC hc
    exact ⟨r, htrace, hlen, hr, hdeck, htC, hrcov⟩
  choose r hr using hchoose
  exact ⟨hDi, hAi, r, hr⟩

end LowDimensionalTopology.Geometry.Surfaces
