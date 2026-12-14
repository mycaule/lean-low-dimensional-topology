/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses the already vendored TauCeti identity-extension theorem; see
THIRD_PARTY_NOTICES.md and External/TauCeti/Topology/Homeomorph/Extend.lean.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCorrectionSupport
public import LowDimensionalTopology.External.TauCeti.Topology.Homeomorph.Extend

/-! Extend the actual inward half-collar correction to the whole completed
source pants, by the identity off its proved compact support. The side is
produced from the actual intrinsic kernel. This is a source homeomorphism;
no target geodesic kernel or global hyperbolic isometry is asserted. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- A given actual intrinsic pants admits its genuine whole completed
source correction. The physical side flag is constructed, and the same
full-period frame and elementary formula hold on the entire collar. -/
theorem OriginalFNIntrinsicPants.exists_completed_angular_pants_correction
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
    {global : Fin 3 → OriginalClosedGeodesic M}
    (D : OriginalFNIntrinsicPants M C global) (i : Fin 3)
    {Γ : Subgroup Deck}
    (hp : let := D.riemannSurface.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ D.model.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers D.model.halfPlaneCover A (D.cuff i).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) (t : ℝ) :
    let S := hCanonicalRegion (hLogDilationSL s)
    let pQ := LiZhongQC.adjustProjection D.model.halfPlaneCover Q
    ∃ (side : Fin 2) (H : closure D.kernel ≃ₜ closure D.kernel),
      (∀ z, pQ z ∈ D.kernel → if side = 0 then z.re < 0 else 0 < z.re) ∧
      (∀ (z : S) (hz : pQ z ∈ closure D.kernel),
        (H ⟨pQ z, hz⟩).val = pQ
          (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t 0 side z)) ∧
      (∀ y, y.val ∉ pQ '' closedCanonicalSlopeBand s → H y = y) ∧
      ∀ y, (H y).val ∈ D.kernel ↔ y.val ∈ D.kernel := by
  let := D.riemannSurface.toRiemannAtlas.toChartedSpace
  let := D.riemannSurface.t2Space
  let S := hCanonicalRegion (hLogDilationSL s)
  let pQ := LiZhongQC.adjustProjection D.model.halfPlaneCover Q
  let U := pQ '' S
  let Z := {y : U // y.val ∈ closure D.kernel}
  let support : Set (closure D.kernel) :=
    Subtype.val ⁻¹' (pQ '' closedCanonicalSlopeBand s)
  obtain ⟨side, hside, hclosedside⟩ :=
    OriginalFNIntrinsicPants.exists_normalized_closed_kernel_side D i hp A Q s hs hAΓ hcov hQA
  obtain ⟨H₀, hH₀, hH₀open⟩ := OriginalFNIntrinsicPants.exists_completed_angular_collar_correction D i hp A Q s hs
    hAΓ hcov hQA t 0 side
  have hS : IsOpen S := by
    change IsOpen (hCanonicalRegion (hLogDilationSL s))
    rw [hCanonicalRegion_logDilation]
    exact isOpen_lt ((continuous_const.mul UpperHalfPlane.continuous_re).abs) UpperHalfPlane.continuous_im
  have hU : IsOpen U := (LiZhongQC.adjustProjection_isUniformization hp Q).1.isLocalHomeomorph.isOpenMap S hS
  let e : Z ≃ₜ {y : closure D.kernel // y.val ∈ U} :=
    { toFun := fun y => ⟨⟨y.val.val, y.property⟩, y.val.property⟩
      invFun := fun y => ⟨⟨y.val.val, y.property⟩, y.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  let j : Z → closure D.kernel := fun y => ⟨y.val.val, y.property⟩
  have hj : IsOpenEmbedding j :=
    (hU.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have hsupport : IsClosed support :=
    (originalCuff_projected_slopeBand_isCompact (D.cuff i) (D.simple i) hp A Q s hs
      hAΓ hcov hQA).isClosed.preimage continuous_subtype_val
  have hsupportj : support ⊆ range j := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ := hy
    refine ⟨⟨⟨y.val, z, closedCanonicalSlopeBand_subset_strip s hz, hzy⟩, y.property⟩, rfl⟩
  have hfix (y : Z) (hy : j y ∉ support) : H₀ y = y := by
    obtain ⟨z, hz, hzy⟩ := y.val.property
    have hzclosed : pQ z ∈ closure D.kernel := hzy.symm ▸ y.property
    have hznot : z ∉ closedCanonicalSlopeBand s := fun h => hy ⟨z, h, hzy⟩
    have hzfix := bookAngularHalfCollarCorrection_eq_self_off_support s hs t side z
      (hclosedside z hzclosed) hznot
    have hsquare := hH₀ ⟨z, hz⟩ hzclosed
    have hey : (⟨⟨pQ z, z, hz, rfl⟩, hzclosed⟩ : Z) = y :=
      Subtype.ext (Subtype.ext hzy)
    rw [hey, hzfix] at hsquare
    exact Subtype.ext (Subtype.ext (hsquare.trans hzy))
  obtain ⟨H, hH, hHoff⟩ := hj.exists_homeomorph_extend H₀ hsupport hsupportj hfix
  refine ⟨side, H, hside, ?_, ?_, ?_⟩
  · intro z hz
    let y : Z := ⟨⟨pQ z, z, z.property, rfl⟩, hz⟩
    exact (congrArg Subtype.val (hH y)).trans (hH₀ z hz)
  · exact hHoff
  · intro y
    by_cases hy : y.val ∈ U
    · let z : Z := ⟨⟨y.val, hy⟩, y.property⟩
      change (H (j z)).val ∈ D.kernel ↔ (j z).val ∈ D.kernel
      rw [hH]
      exact hH₀open z
    · have hyoff : y ∉ support := by
        rintro ⟨z, hz, hzy⟩
        exact hy ⟨z, closedCanonicalSlopeBand_subset_strip s hz, hzy⟩
      rw [hHoff y hyoff]

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
