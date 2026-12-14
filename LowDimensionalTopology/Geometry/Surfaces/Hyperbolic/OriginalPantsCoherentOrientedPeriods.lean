/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsLabeledCoherentMatrices
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicOrientedPeriod
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsCoherentPeripheralMatrices
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian

/-- Any given ordering and full BV lengths of the original simple cuffs
admit coherent, exactly oriented full-period matrices on the unchanged
original own extension. Only the permitted existential parametrizations change. -/
theorem pantsOriginalKernel_given_cuffs_coherent_oriented_periods
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (P : Set X) (z : M.discCover ⁻¹' P)
    (hP : IsHyperbolicPairOfPants M P)
    (q : Fin 3 → OriginalClosedGeodesic (pantsNielsenExtensionModel M P z))
    (hq : ∀ i, Function.Injective
      ((q i).periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P z))
    (hdistinct : Function.Injective (fun i => range (q i).curve))
    (hcensus : range (fun i => range (q i).curve) =
      {T | ∃ x ∈ frontier (pantsNielsenKernel M P z),
        connectedComponentIn (frontier (pantsNielsenKernel M P z)) x = T}) :
    let N := pantsNielsenExtensionModel M P z
    ∃ b : FreeGroupBasis (Fin 2) N.group,
    ∃ D A : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      discCayleyMobius D = (b 0).val ∧ discCayleyMobius A = (b 1).val ∧
      Subgroup.closure ({discCayleyMobius D, discCayleyMobius A} : Set complexMobiusGroup) = N.group ∧
      ∃ r : Fin 3 → OriginalClosedGeodesic N,
        ∀ i : Fin 3,
          let C := ![D, A, (A * D)⁻¹] i
          range (r i).curve = range (q i).curve ∧ (r i).length = (q i).length ∧
          Function.Injective ((r i).periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P z) ∧
          (∀ w : ℍ, N.halfPlaneCover (C • w) = N.halfPlaneCover w) ∧
          4 < (Matrix.trace C.val) ^ 2 ∧ LiZhongQC.Covers N.halfPlaneCover C (r i).toLoop := by
  classical
  let N := pantsNielsenExtensionModel M P z
  obtain ⟨b, D, A, hD, hA, hgen, hperiods⟩ :=
    pantsOriginalKernel_given_cuffs_coherent_peripheral_matrices M P z hP q hq hdistinct hcensus
  have hword (i : Fin 3) : discCayleyMobius (![D, A, (A * D)⁻¹] i) =
      (pantsBasisPeripheralWord b i).val := by
    fin_cases i
    · exact hD
    · exact hA
    · change originalDiscPeriodHom (A * D)⁻¹ = _
      rw [map_inv, map_mul]
      change (discCayleyMobius A * discCayleyMobius D)⁻¹ = _
      rw [hA, hD]
      rfl
  have hdeck (i : Fin 3) : ∀ w : ℍ,
      N.halfPlaneCover ((![D, A, (A * D)⁻¹] i) • w) = N.halfPlaneCover w := by
    apply (N.cayley_conjugate_mem_group_iff_deck _).mp
    change discCayleyMobius _ ∈ N.group
    rw [hword i]
    exact (pantsBasisPeripheralWord b i).property
  have hchoose (i : Fin 3) : ∃ r : OriginalClosedGeodesic N,
      range r.curve = range (q i).curve ∧ r.length = (q i).length ∧
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P z) ∧
      4 < (Matrix.trace (![D, A, (A * D)⁻¹] i).val) ^ 2 ∧
      LiZhongQC.Covers N.halfPlaneCover (![D, A, (A * D)⁻¹] i) r.toLoop := by
    obtain ⟨hC, htC, hcov, _haxis, _hlen⟩ := hperiods i
    obtain ⟨r, hr, hrcov, htrace, hlen⟩ :=
      (q i).exists_oriented_full_period (hq i) _ (hdeck i) hC htC hcov
    exact ⟨r, htrace, hlen, hr, htC, hrcov⟩
  choose r hr using hchoose
  exact ⟨b, D, A, hD, hA, hgen, r, fun i =>
    ⟨(hr i).1, (hr i).2.1, (hr i).2.2.1, hdeck i, (hr i).2.2.2.1, (hr i).2.2.2.2⟩⟩

end LowDimensionalTopology.Geometry.Surfaces
