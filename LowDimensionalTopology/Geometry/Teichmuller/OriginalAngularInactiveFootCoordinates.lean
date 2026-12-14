/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularSelectedFootCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCorrectedCuffMaps

/-! Every selected foot of an unchanged global cuff is the raw marking
image of the SAME original selected foot. The actual compact angular
support avoids that entire cuff, so the same completed source correction
fixes its intrinsic foot even when other local labels are active. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => SL(2, ℝ)

/-- The same whole source maps fix both actual selected feet of every
inactive global cuff; no identification of different intrinsic copies is made. -/
theorem OriginalFNRealization.inactive_selected_feet_eq_marked_source
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hA : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (H : ∀ a, closure (D.pants a).kernel ≃ₜ closure (D.pants a).kernel)
    (hoff : ∀ a y, (D.pants a).projection y.val ∉
      LiZhongQC.adjustProjection M.halfPlaneCover Q '' closedCanonicalSlopeBand s → H a y = y)
    (m : X ≃ₜ Y) (k : Fin (3 * g - 3)) (hk : k ≠ j) (d : Fin 2 → Y)
    (hselected : ∀ c, d c = m ((D.pants (inc.copy (k, c)).1).projection
      (H (inc.copy (k, c)).1
        ⟨(D.seam (k, c)).curve 0, D.seam_closed (k, c) (mem_range_self 0)⟩).val)) :
    ∀ c, d c = m (D.foot (k, c)).val := by
  intro c
  let a := (inc.copy (k, c)).1
  let i := (inc.copy (k, c)).2
  have hi : (inc.copy.symm (a, i)).1 ≠ j := by
    simpa only [a, i, Prod.eta, Equiv.symm_apply_apply] using hk
  have hfix := OriginalFNRealization.completed_correction_fixes_inactive_cuff
    D j hp A Q s hs hA hcov hQA a (H a) (hoff a) i hi
      ⟨(D.seam (k, c)).curve 0, D.seam_start (k, c)⟩
  rw [hselected c, hfix]
  rfl

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
