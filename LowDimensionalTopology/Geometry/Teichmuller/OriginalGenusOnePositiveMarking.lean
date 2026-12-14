/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalQuasiconformalSmoothing
public import Mathlib.LinearAlgebra.Orientation

/-! Original genus-one surfaces admit an actual positive smooth marking.
The two genuine plane covers supply their full period lattices. Adjusting
their real bases to the same orientation changes only signs, preserves
these exact lattices, and supplies a positive real-linear comparison.
Its actual descended map is proved QC before the established smoothing
theorem is used. No positive homeomorphism or QC marking is an input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Module Topology
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

private theorem span_adjustToOrientation (b : Basis (Fin 2) ℝ ℂ)
    (o : Orientation ℝ ℂ (Fin 2)) :
    Submodule.span ℤ (range (b.adjustToOrientation o)) = Submodule.span ℤ (range b) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rcases b.adjustToOrientation_apply_eq_or_eq_neg o i with he | he
    · rw [he]
      exact Submodule.subset_span (mem_range_self i)
    · rw [he]
      exact Submodule.neg_mem _ (Submodule.subset_span (mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rcases b.adjustToOrientation_apply_eq_or_eq_neg o i with he | he
    · rw [← he]
      exact Submodule.subset_span (mem_range_self i)
    · have h : b i = -(b.adjustToOrientation o i) := by rw [he, neg_neg]
      rw [h]
      exact Submodule.neg_mem _ (Submodule.subset_span (mem_range_self i))

/-- Arbitrary genuine period pairs have a positive real-linear comparison
carrying exactly the entire source lattice onto the target lattice. -/
theorem exists_positive_linear_period_comparison (L₀ L₁ : PeriodPair) :
    ∃ A : ℂ ≃L[ℝ] ℂ, 0 < LinearMap.det A.toLinearMap ∧
      ∀ z : ℂ, z ∈ L₀.lattice ↔ A z ∈ L₁.lattice := by
  let o := Complex.basisOneI.orientation
  let b := L₀.basis.adjustToOrientation o
  let c := L₁.basis.adjustToOrientation o
  let A := b.equivFunL.trans c.equivFunL.symm
  have hcoord (z : ℂ) : c.equivFun (A z) = b.equivFun z := by
    change c.equivFunL (c.equivFunL.symm (b.equivFunL z)) = _
    exact c.equivFunL.apply_symm_apply _
  have hmap : b.map A.toLinearEquiv = c := by
    ext i
    apply c.equivFun.injective
    rw [Basis.map_apply]
    change c.equivFun (A (b i)) = c.equivFun (c i)
    rw [hcoord]
    simp
  have hdet : 0 < LinearMap.det A.toLinearMap := by
    apply (b.orientation_comp_linearEquiv_eq_iff_det_pos A.toLinearEquiv).mp
    rw [hmap]
    exact (L₁.basis.orientation_adjustToOrientation o).trans
      (L₀.basis.orientation_adjustToOrientation o).symm
  refine ⟨A, hdet, ?_⟩
  intro z
  rw [PeriodPair.lattice_eq_span_range_basis, PeriodPair.lattice_eq_span_range_basis,
    ← span_adjustToOrientation L₀.basis o, ← span_adjustToOrientation L₁.basis o,
    complexIntegerSpan_mem_iff_coordinates, complexIntegerSpan_mem_iff_coordinates]
  rw [show (L₁.basis.adjustToOrientation o).equivFun (A z) =
      (L₀.basis.adjustToOrientation o).equivFun z from hcoord z]

universe u

/-- The actual positive real-linear map of the two original full period
lattices descends to a genuine QC map, and the proved smoothing theorem
produces a positive smooth equivalence in the unchanged original atlases. -/
theorem genus_one_exists_positive_smooth_equiv
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (S : ClosedRiemannSurface Y)
    (hR : R.HasGenus 1) (hS : S.HasGenus 1) :
    ∃ F : SmoothSurfaceEquiv R.toRiemannSurface S.toRiemannSurface,
      PreservesComplexOrientation R.toRiemannAtlas S.toRiemannAtlas F.toHomeomorph := by
  let := R.t2Space
  let := S.t2Space
  let := R.connectedSpace
  let := S.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := S.toRiemannAtlas.isManifold
  obtain ⟨L₀, p₀, hc₀, hd₀, hs₀, hp₀⟩ := s24q_torus_cover (R.hasSourceGenus hR)
  obtain ⟨L₁, p₁, hc₁, hd₁, hs₁, hp₁⟩ := s24q_torus_cover (S.hasSourceGenus hS)
  obtain ⟨A, hdet, hΛ⟩ := exists_positive_linear_period_comparison L₀ L₁
  obtain ⟨q, hq⟩ := s24q_tq_q hc₀ hs₀ hp₀ hc₁ hs₁ hp₁ hdet
    (fun z hz => (hΛ z).mp hz) (fun z hz => (hΛ z).mpr hz)
  have hqc : IsQCRS q := s24q_tq_qc hc₀ hd₀ hs₀ hc₁ hd₁ hdet hq
  obtain ⟨K, hK⟩ := hqc
  obtain ⟨F, hF, _hh, _hbound⟩ := quasiconformalSmoothing_proved R S q K hK.1 hK 1 zero_lt_one
  exact ⟨F, hF⟩

end LowDimensionalTopology.Geometry.Teichmuller
