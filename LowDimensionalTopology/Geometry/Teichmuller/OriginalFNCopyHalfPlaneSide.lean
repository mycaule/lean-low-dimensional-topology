/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPositiveNormalizerSide

/-! The physical side of each specified intrinsic copy is defined by its
actual original seam under an actual positive full-period normalization.
The proved normalization and lift independence makes this intrinsic to
that copy. The original universal left-copy predicate is recovered exactly;
existence of opposite sides and marked-transport naturality remain separate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g}

/-- A specified intrinsic copy lies on the physical left when an actual
lift of its given original seam has negative inward real germ in a
positive normalization of the same oriented full original cuff period. -/
def originalFNCopyLiesLeft (D : OriginalFNRealization M inc)
    (j : Fin (3 * g - 3)) (c : Fin 2) : Prop :=
  let := R.toRiemannAtlas.toChartedSpace
  ∃ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
    (_hp : LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (s : ℝ),
    0 < s ∧ A ∈ Γ ∧
    LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop ∧
    realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s) ∧
    ∃ v : C(I, ℍ),
      (∀ u : I, LiZhongQC.adjustProjection M.halfPlaneCover Q (v u) =
        (D.pants (inc.copy (j, c)).1).projection ((D.seam (j, c)).curve u)) ∧
      (v 0 : ℂ).re = 0 ∧
      ∃ ε : ℝ, 0 < ε ∧
        ∀ u : I, 0 < (u : ℝ) → (u : ℝ) < ε → (v u : ℂ).re < 0

/-- Any actual positive normalization and actual starting-axis lift
detects the same physical copy-side predicate. Its value is the sign at
any specified strict interior time of the unchanged original seam. -/
theorem originalFNCopyLiesLeft_iff_lift_re_neg
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3)) (c : Fin 2)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (s : ℝ) (hs : 0 < s)
    (hAΓ : A ∈ Γ) (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (v : C(I, ℍ))
    (hv : ∀ u : I, LiZhongQC.adjustProjection M.halfPlaneCover Q (v u) =
      (D.pants (inc.copy (j, c)).1).projection ((D.seam (j, c)).curve u))
    (h0 : (v 0 : ℂ).re = 0) (t : I) (ht : t ∈ Ioo (0 : I) 1) :
    originalFNCopyLiesLeft D j c ↔ (v t : ℂ).re < 0 := by
  let := R.toRiemannAtlas.toChartedSpace
  constructor
  · rintro ⟨Γ', hp', A', Q', s', hs', hAΓ', hcov', hQA', w, hw, hw0, hneg⟩
    have hwneg := (D.normalized_seam_lift_negative_germ_iff j hp' A' Q' s' hs'
      hAΓ' hcov' hQA' c w hw t ht).mp hneg
    exact (original_positive_normalized_path_lifts_same_side (D.cuff j) (D.simple j)
      hp' hp A' Q' A Q s' s hs' hs hAΓ' hAΓ hcov' hcov hQA' hQA
      ((D.pants (inc.copy (j, c)).1).projection.comp (D.seam (j, c)).curve)
      w v hw hv hw0 h0 t).1.mp hwneg
  · intro hneg
    exact ⟨Γ, hp, A, Q, s, hs, hAΓ, hcov, hQA, v, hv, h0,
      (D.normalized_seam_lift_negative_germ_iff j hp A Q s hs hAΓ hcov hQA c v hv t ht).mpr hneg⟩

/-- The original universal negative-germ predicate is exactly the claim
that the specified physical-left copies are the singleton chosen label.
All actual normalization and lift quantifiers are discharged by the
proved geometric independence, rather than assumed as a certificate. -/
theorem OriginalFNCopyLeftGerm.iff_copyLiesLeft
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3)) (left : Fin 2) :
    OriginalFNCopyLeftGerm D j left ↔
      ∀ c : Fin 2, originalFNCopyLiesLeft D j c ↔ c = left := by
  let := R.toRiemannAtlas.toChartedSpace
  let t : I := ⟨1 / 2, by norm_num⟩
  have ht : t ∈ Ioo (0 : I) 1 := by
    change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    constructor <;> norm_num
  constructor
  · intro h c
    obtain ⟨Γ, hp, A, Q, s, hs, hAΓ, hcov, hQA, v, hv, h0⟩ :=
      D.exists_normalized_seam_lift j c
    exact (originalFNCopyLiesLeft_iff_lift_re_neg D j c hp A Q s hs hAΓ hcov hQA v hv h0 t ht).trans
      ((D.normalized_seam_lift_negative_germ_iff j hp A Q s hs hAΓ hcov hQA c v hv t ht).symm.trans
        (h Γ hp A Q s hs hAΓ hcov hQA c v hv h0))
  · intro h
    dsimp only [OriginalFNCopyLeftGerm]
    intro Γ hp A Q s hs hAΓ hcov hQA c v hv h0
    exact (D.normalized_seam_lift_negative_germ_iff j hp A Q s hs hAΓ hcov hQA c v hv t ht).trans
      ((originalFNCopyLiesLeft_iff_lift_re_neg D j c hp A Q s hs hAΓ hcov hQA v hv h0 t ht).symm.trans
        (h c))

end LowDimensionalTopology.Geometry.Teichmuller
