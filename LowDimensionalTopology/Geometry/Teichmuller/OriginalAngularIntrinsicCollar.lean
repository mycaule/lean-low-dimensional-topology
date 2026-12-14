/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularPantsCollarCorrection
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNShortestSeams
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsReflectionTransport

/-! The completed-collar construction on each actual specified intrinsic
pants and its specified cuff. Every open-kernel lift lies on one actual
side of its boundary axis; this follows from its proved convexity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}

set_option backward.isDefEq.respectTransparency false in
/-- A specified intrinsic cuff produces the actual completed collar
correction in any given full positive frame of its own original model. -/
theorem OriginalFNIntrinsicPants.exists_completed_angular_collar_correction
    (D : OriginalFNIntrinsicPants M C global) (i : Fin 3)
    {Γ : Subgroup Deck}
    (hp : let := D.riemannSurface.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ D.model.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers D.model.halfPlaneCover A (D.cuff i).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (t : ℝ) (left c : Fin 2) :
    let S := hCanonicalRegion (hLogDilationSL s)
    let pQ := LiZhongQC.adjustProjection D.model.halfPlaneCover Q
    let U := pQ '' S
    ∃ H : {y : U // y.val ∈ closure D.kernel} ≃ₜ {y : U // y.val ∈ closure D.kernel},
      (∀ (z : S) (hz : pQ z ∈ closure D.kernel),
        (H ⟨⟨pQ z, z, z.property, rfl⟩, hz⟩).val.val =
          pQ (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t left c z)) ∧
      ∀ y, (H y).val.val ∈ D.kernel ↔ y.val.val ∈ D.kernel := by
  have hx : (D.cuff i).curve 0 ∈ frontier D.kernel := by
    rw [D.frontier_eq_iUnion_cuff]
    exact mem_iUnion.mpr ⟨i, mem_range_self 0⟩
  exact originalPants_exists_completed_collar_correction D.kernel_isHyperbolicPairOfPants
    (D.cuff i) (D.simple i) hx (D.cuff_connectedComponentIn i (mem_range_self 0)).symm
    hp A Q s hs hAΓ hcov hQA t left c

set_option backward.isDefEq.respectTransparency false in
/-- The actual normalized open intrinsic kernel lies entirely on one
strict side of this same full cuff axis, with no side certificate. -/
theorem OriginalFNIntrinsicPants.normalized_kernel_side_cases
    (D : OriginalFNIntrinsicPants M C global) (i : Fin 3)
    {Γ : Subgroup Deck}
    (hp : let := D.riemannSurface.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ D.model.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers D.model.halfPlaneCover A (D.cuff i).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    let pQ := LiZhongQC.adjustProjection D.model.halfPlaneCover Q
    (∀ z, pQ z ∈ D.kernel → z.re < 0) ∨ (∀ z, pQ z ∈ D.kernel → 0 < z.re) := by
  let := D.riemannSurface.toRiemannAtlas.toChartedSpace
  let pQ := LiZhongQC.adjustProjection D.model.halfPlaneCover Q
  have hpre : HConvex (pQ ⁻¹' D.kernel) :=
    D.kernel_preimage_hConvex.isometry_preimage (isometry_smul ℍ Q⁻¹)
  have hne (z : ℍ) (hz : pQ z ∈ D.kernel) : z.re ≠ 0 := by
    intro he
    have hq : pQ z ∈ range (D.cuff i).curve := by
      rw [originalCuff_normalized_axis_image (D.cuff i) hp A Q s hs hAΓ hcov hQA]
      exact ⟨z, he, rfl⟩
    have hf : pQ z ∈ frontier D.kernel := by
      rw [D.frontier_eq_iUnion_cuff]
      exact mem_iUnion.mpr ⟨i, hq⟩
    exact ((D.kernel_isHyperbolicPairOfPants.1.frontier_eq ▸ hf).2) hz
  have hsub : pQ ⁻¹' D.kernel ⊆ {z : ℍ | z.re < 0} ∪ {z : ℍ | 0 < z.re} := by
    intro z hz
    exact lt_or_gt_of_ne (hne z hz)
  exact hpre.isPreconnected.subset_or_subset
    (isOpen_lt UpperHalfPlane.continuous_re continuous_const)
    (isOpen_lt continuous_const UpperHalfPlane.continuous_re)
    (disjoint_left.mpr fun z hn hp => lt_asymm hn hp) hsub

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
