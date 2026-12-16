/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNNormalizedAxisSides
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsHomeomorphicTargetTransport

/-! The book's actual left-copy labels exist and are preserved by every
original marked pants transport. The actual universal-cover homeomorphism,
its positive full-cuff frames, its unit anchor and its preservation of both
physical sides are constructed from the original records. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian

set_option maxHeartbeats 1200000 in
/-- The complete original book-left contract, with the literal copy labels,
all positive full-period normalizers and all original inward seam germs.
No covering lift, local orientation or side witness is an extra input. -/
theorem originalFNBookLeftCopyTransport_proved
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    {inc : OriginalFNCuffIncidence g} (D₀ : OriginalFNRealization M inc) :
    ∃ left : Fin (3 * g - 3) → Fin 2,
      (∀ j, OriginalFNCopyLeftGerm D₀ j (left j)) ∧
      ∀ (m : MarkedRiemannSurface.{0, 0} R)
        (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
        (D : OriginalFNRealization N inc),
        OriginalFNMarkedTransport D₀ m D →
        ∀ j, OriginalFNCopyLeftGerm D j (left j) := by
  obtain ⟨left, hleft⟩ := D₀.exists_copyLeftLabels
  refine ⟨left, hleft, ?_⟩
  intro m N D t j
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ₀, hp₀, A₀, Q₀, s₀, hs₀, hA₀, hcov₀, hQ₀, v, hv, hv₀⟩ :=
    D₀.exists_normalized_seam_lift j (left j)
  let u := originalSLDiscCoordinate (Q₀⁻¹ • v 0)
  have hu : M.discCover u = (D₀.foot (j, left j)).val := hv 0
  have haxis₀ : (Q₀ • originalSLDiscCoordinate.symm u).re = 0 := by
    change (Q₀ • originalSLDiscCoordinate.symm
      (originalSLDiscCoordinate (Q₀⁻¹ • v 0))).re = 0
    rw [originalSLDiscCoordinate.symm_apply_apply, smul_inv_smul]
    exact hv₀
  obtain ⟨Fd, hFd⟩ := M.exists_homeomorphic_disc_lift N t.map u
  let := m.surface.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hp, A, Q, s, hs, hA, hcov, hQ, hFi⟩ :=
    t.exists_unit_anchored_positive_target_cuff_frame j Fd hFd hp₀ A₀ Q₀ s₀ hs₀ hA₀ hcov₀ hQ₀
  let F := normalizedOriginalFNDiscLift Fd Q₀ Q
  have hF : ∀ z, LiZhongQC.adjustProjection N.halfPlaneCover Q (F z) =
      t.map (LiZhongQC.adjustProjection M.halfPlaneCover Q₀ z) :=
    t.normalizedDiscLift_cover_square Fd hFd Q₀ Q
  have hi : imaginaryAxisParam 0 = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext_re_im <;> simp [imaginaryAxisParam]
  have hanchor : (F (imaginaryAxisParam 0)).re = 0 := by rw [hi, hFi]; rfl
  obtain ⟨κ, _hκc, _hκm, hκ⟩ := t.anchored_normalized_axis_strictMono j hp₀ hp
    A₀ Q₀ A Q s₀ s hs₀ hs hA₀ hA hcov₀ hcov hQ₀ hQ F hF hanchor
  have haxis := normalizedOriginalFNDiscLift_axis_point Fd Q₀ Q κ hκ u haxis₀
  have hside (z : extendedUnitDisc) (hz : (Q₀ • originalSLDiscCoordinate.symm z).re < 0) :
      (Q • originalSLDiscCoordinate.symm (Fd z)).re < 0 := by
    have hh := (t.normalizedLift_real_sides_of_unit_anchor j hp₀ hp
      A₀ Q₀ A Q s₀ s hs₀ hs hA₀ hA hcov₀ hcov hQ₀ hQ F hF hFi
      (Q₀ • originalSLDiscCoordinate.symm z)).1.mpr hz
    change (normalizedOriginalFNDiscLift Fd Q₀ Q
      (Q₀ • originalSLDiscCoordinate.symm z)).re < 0 at hh
    simpa only [normalizedOriginalFNDiscLift_apply, inv_smul_smul,
      originalSLDiscCoordinate.apply_symm_apply] using hh
  exact t.copyLeftGerm_of_discLift_negative_side j (left j) (hleft j) Fd hFd hp₀ hp
    A₀ Q₀ A Q s₀ s hs₀ hs hA₀ hA hcov₀ hcov hQ₀ hQ u hu haxis₀ haxis hside

end LowDimensionalTopology.Geometry.Teichmuller
