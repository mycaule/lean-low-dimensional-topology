/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularNativeAtlas

/-! The actual original angular family is produced together with its
genuine native hyperbolic chart geometry. The raw markings, coefficients,
canonical lifts and all target uniformizations are retained for every
real parameter; no family or target-isometry certificate is an input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped UpperHalfPlane Manifold

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- Every prescribed simple original cuff and full-period positive frame
produce actual angular markings with native hyperbolic atlas germs, while
retaining the literal coefficients and normalized lifts at every time. -/
theorem originalCuff_exists_actual_angular_native_atlas_family
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hA : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    let := R.toRiemannAtlas.toChartedSpace
    let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
    let ΓQ := Γ.map (MulAut.conj Q).toMonoidHom
    let θ := canonicalBandWidth s hs
    ∃ (m : ℝ → LiZhongQC.MarkedRS X) (F : ℝ → (ℍ ≃ₜ ℍ)), ∀ t : ℝ,
      (∀ z : ℍ, (F t z : ℂ) = LiZhongQC.s27u_fSym (rightCosetCoefficientSum θ ΓQ s t) z) ∧
      LiZhongQC.IsUniformization (LiZhongQC.s27u_conjGroup ΓQ (F t))
        (LiZhongQC.s27u_proj pQ (m t).marking (F t)) ∧
      LiZhongQC.IsNormalizedLift pQ (LiZhongQC.s27u_proj pQ (m t).marking (F t))
        (m t).marking (F t)
        (OnePoint.map (LiZhongQC.s27u_fSym (rightCosetCoefficientSum θ ΓQ s t))) ∧
      (LiZhongQC.s27u_liftCoeff pQ (m t).marking =ᵐ[volume.restrict LiZhongQC.upperHalf]
        rightCosetCoefficientSum θ ΓQ s t) ∧
      ∀ N : HyperbolicSurfaceModel (m t).X.toNative.toRiemannSurface,
        let T := angularRawInverseChart pQ (m t).marking θ s t
        ∀ i z, N.halfPlaneCover z ∈ (T i).source →
          ∃ B : Deck, (fun w => T i (N.halfPlaneCover w)) =ᶠ[𝓝 z] fun w => B • w := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  let ΓQ := Γ.map (MulAut.conj Q).toMonoidHom
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let θ := canonicalBandWidth s hs
  have hpQ : LiZhongQC.IsUniformization ΓQ pQ := LiZhongQC.adjustProjection_isUniformization hp Q
  let : Countable ΓQ := (LiZhongQC.h36p_countable (LiZhongQC.utm_x2_isFuchsian hpQ)).to_subtype
  obtain ⟨m, F, hMF⟩ := exists_actual_angular_marked_family R hpQ θ s
    (originalCuff_angular_one_support_of_covers q hq hp A Q s hs hA hcov hQA)
  refine ⟨m, F, fun t => ?_⟩
  obtain ⟨hF, hU, hN, hμ⟩ := hMF t
  refine ⟨hF, hU, hN, hμ, ?_⟩
  intro N
  exact originalCuff_raw_native_cover_realSL_germ q hq hp A Q s hs hA hcov hQA
    (m t).X (m t).marking (F t) t hF hU N

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
