module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMirrorNativeDirections
public import LowDimensionalTopology.Geometry.Teichmuller.FixedBersReflectionAutomorphic
public import LowDimensionalTopology.Geometry.Teichmuller.NativeNonzeroBersDerivative
public import Mathlib.Topology.Instances.RealVectorSpace

/-!
# The actual native reflected direction in the Bers derivative

The original reflected source coefficient represents the same native
direction operator. The full projection square therefore differentiates
to the conjugate-linear weighted Bers square in every compatible direction.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.SourceDiscReflection

open Surfaces GammaMeasurableBeltrami BersWeighted NormalizedCoefficientTransport

variable {Γ Γσ : Subgroup Deck} (hΓ : LiZhongQC.IsFuchsian Γ)
    (hΓσ : LiZhongQC.IsFuchsian Γσ)
    (σ : ℍ ≃ₜ ℍ) (hσ : ∀ τ : ℍ, (σ τ : ℂ) = -star (τ : ℂ))
    (hs : ∀ γ ∈ Γσ, ∃ γ₀ ∈ Γ, ∀ τ : ℍ, σ (γ • τ) = γ₀ • σ τ)
    (ht : ∀ γ₀ ∈ Γ, ∃ γ ∈ Γσ, ∀ τ : ℍ, σ (γ • τ) = γ₀ • σ τ)

/-- The unchanged native projection commutes with the actual selected reflection on its full ball. -/
theorem automorphicProjection_nativeMirrorDirection (ν : Ball Γ) :
    automorphicProjection hΓσ (nativeMirrorDirection σ hσ hs ν.val) =
      automorphicFixedBersReflection σ hσ hs ht (automorphicProjection hΓ ν.val) := by
  let νσ := fromSourceGamma (fixedBersReflectionGamma σ hσ hs (toSourceGamma ν))
  rw [← nativeMirrorDirection_fromSourceGamma σ hσ hs ν]
  apply Automorphic.toSource_injective
  apply Subtype.ext
  rw [automorphicFixedBersReflection_toSource,
    automorphicProjection_toSource_eq hΓσ νσ.val (Ball.norm_lt_one νσ),
    automorphicProjection_toSource_eq hΓ ν.val (Ball.norm_lt_one ν)]
  exact (sourceBers_congr_ae (toSourceGamma νσ)
    (fixedBersReflectionGamma σ hσ hs (toSourceGamma ν))
    (toSourceGamma_fromSourceGamma_ae
      (fixedBersReflectionGamma σ hσ hs (toSourceGamma ν)))).trans
    (rawBers_fixedBersReflection (toSourceGamma ν).val)

/-- Every genuine nonzero Bers derivative transports the actual native reflected direction. -/
theorem nonzeroBersDerivative_nativeMirrorDirection
    {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (R : ClosedRiemannSurface A) (Rσ : ClosedRiemannSurface B)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) (hgenusσ : Rσ.HasGenus g)
    {p : ℍ → A} {pσ : ℍ → B}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)
    (hpσ : letI := Rσ.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γσ pσ)
    (ν : Ball Γ) (δ : GammaMeasurableBeltrami.Space Γ) :
    let νσ := fromSourceGamma (fixedBersReflectionGamma σ hσ hs (toSourceGamma ν))
    automorphicFixedBersReflection σ hσ hs ht
        (nonzeroBersDerivative R hp hg hgenus hΓ ν δ) =
      nonzeroBersDerivative Rσ hpσ hg hgenusσ hΓσ νσ
        (nativeMirrorDirection σ hσ hs δ) := by
  let : ContinuousAdd (GammaMeasurableBeltrami.Space Γ) :=
    (Submodule.isTopologicalAddGroup (compatibleSubmodule Γ)).toContinuousAdd
  let : ContinuousAdd (Automorphic Γσ) :=
    (Submodule.isTopologicalAddGroup (automorphicSubmodule Γσ)).toContinuousAdd
  let : IsScalarTower ℝ ℂ (GammaMeasurableBeltrami.Space Γ) :=
    Submodule.isScalarTower (S := ℝ) (compatibleSubmodule Γ)
  let : IsScalarTower ℝ ℂ (GammaMeasurableBeltrami.Space Γσ) :=
    Submodule.isScalarTower (S := ℝ) (compatibleSubmodule Γσ)
  let : IsScalarTower ℝ ℂ (Automorphic Γ) :=
    Submodule.isScalarTower (S := ℝ) (automorphicSubmodule Γ)
  let : IsScalarTower ℝ ℂ (Automorphic Γσ) :=
    Submodule.isScalarTower (S := ℝ) (automorphicSubmodule Γσ)
  let : ContinuousSMul ℝ (GammaMeasurableBeltrami.Space Γ) :=
    SMulMemClass.continuousSMul (M := ℝ) ((compatibleSubmodule Γ).restrictScalars ℝ)
  let : ContinuousSMul ℝ (GammaMeasurableBeltrami.Space Γσ) :=
    SMulMemClass.continuousSMul (M := ℝ) ((compatibleSubmodule Γσ).restrictScalars ℝ)
  let : ContinuousSMul ℝ (Automorphic Γ) :=
    SMulMemClass.continuousSMul (M := ℝ) ((automorphicSubmodule Γ).restrictScalars ℝ)
  let : ContinuousSMul ℝ (Automorphic Γσ) :=
    SMulMemClass.continuousSMul (M := ℝ) ((automorphicSubmodule Γσ).restrictScalars ℝ)
  let νσ := fromSourceGamma (fixedBersReflectionGamma σ hσ hs (toSourceGamma ν))
  let S := nativeMirrorDirection σ hσ hs
  let K := automorphicFixedBersReflection σ hσ hs ht
  let SR : GammaMeasurableBeltrami.Space Γ →L[ℝ] GammaMeasurableBeltrami.Space Γσ :=
    S.toLinearMap.toAddMonoidHom.toRealLinearMap S.continuous
  let KR : Automorphic Γ →L[ℝ] Automorphic Γσ :=
    K.toLinearEquiv.toLinearMap.toAddMonoidHom.toRealLinearMap K.continuous
  have hleft := KR.hasFDerivAt.comp ν.val
    ((hasFDerivAt_automorphicProjection_nonzero R hp hg hgenus hΓ ν).restrictScalars ℝ)
  have hbase : νσ.val = SR ν.val := nativeMirrorDirection_fromSourceGamma σ hσ hs ν
  have htarget :=
    (hasFDerivAt_automorphicProjection_nonzero Rσ hpσ hg hgenusσ hΓσ νσ).restrictScalars ℝ
  rw [hbase] at htarget
  have hright := htarget.comp
    (f := (SR : GammaMeasurableBeltrami.Space Γ → GammaMeasurableBeltrami.Space Γσ))
    ν.val SR.hasFDerivAt
  have heq :
      (fun ξ : GammaMeasurableBeltrami.Space Γ => KR (automorphicProjection hΓ ξ))
        =ᶠ[𝓝 ν.val]
      (fun ξ : GammaMeasurableBeltrami.Space Γ => automorphicProjection hΓσ (SR ξ)) := by
    have hnear : ∀ᶠ ξ : GammaMeasurableBeltrami.Space Γ in 𝓝 ν.val, ‖ξ‖ < 1 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (Ball.norm_lt_one ν)
    filter_upwards [hnear] with ξ hξ
    let ξball : Ball Γ := ⟨ξ, by simpa only [Metric.mem_ball, dist_zero_right] using hξ⟩
    exact (automorphicProjection_nativeMirrorDirection hΓ hΓσ σ hσ hs ht ξball).symm
  have hd := (hleft.congr_of_eventuallyEq heq.symm).unique hright
  exact congrArg
    (fun L : GammaMeasurableBeltrami.Space Γ →L[ℝ] Automorphic Γσ => L δ) hd

end LowDimensionalTopology.Geometry.Teichmuller.SourceDiscReflection
