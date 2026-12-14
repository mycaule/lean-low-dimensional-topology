module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMirrorCayleyCoefficients
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Module.Star

/-!
# Native coefficient directions for the selected mirror

The selected minus-conjugation is Mathlib's determinant-negative upper
half-plane action and preserves the existing hyperbolic measure. Composition
and complex conjugation therefore give an actual continuous semilinear map
of the original L-infinity spaces. The source deck relation preserves
compatibility, and the map agrees with the existing source reflection on
every coefficient in the original ball.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Complex Set MeasureTheory Filter
open scoped ENNReal ComplexConjugate UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.SourceDiscReflection

open Surfaces LiZhongQC GammaMeasurableBeltrami BersWeighted

/-- The selected upper-half-plane mirror preserves the actual hyperbolic volume. -/
theorem nativeMirror_measurePreserving (σ : ℍ ≃ₜ ℍ)
    (hσ : ∀ τ : ℍ, (σ τ : ℂ) = -conj (τ : ℂ)) :
    MeasurePreserving σ (volume : Measure ℍ) volume := by
  have heq : (σ : ℍ → ℍ) = fun τ => UpperHalfPlane.J • τ := by
    funext τ
    apply UpperHalfPlane.ext
    exact (hσ τ).trans (UpperHalfPlane.coe_J_smul τ).symm
  rw [heq]
  exact measurePreserving_smul UpperHalfPlane.J volume

/-- Reflection of genuine ambient classes, with the original selected point map. -/
def nativeMirrorAmbient (σ : ℍ ≃ₜ ℍ)
    (hσ : ∀ τ : ℍ, (σ τ : ℂ) = -conj (τ : ℂ)) : Ambient →L⋆[ℂ] Ambient :=
  (((starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap).compLpL (⊤ : ℝ≥0∞) volume).comp
    (Lp.compMeasurePreservingₗᵢ ℂ σ (nativeMirror_measurePreserving σ hσ)).toContinuousLinearMap

/-- The actual reflected class has the literal conjugate representative almost everywhere. -/
theorem nativeMirrorAmbient_coe_ae (σ : ℍ ≃ₜ ℍ)
    (hσ : ∀ τ : ℍ, (σ τ : ℂ) = -conj (τ : ℂ)) (μ : Ambient) :
    nativeMirrorAmbient σ hσ μ =ᵐ[volume] fun τ : ℍ => conj (μ (σ τ)) := by
  let P : Ambient := Lp.compMeasurePreserving σ (nativeMirror_measurePreserving σ hσ) μ
  have hC : nativeMirrorAmbient σ hσ μ =ᵐ[volume] fun τ : ℍ => conj (P τ) := by
    change ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap.compLpL
      (⊤ : ℝ≥0∞) volume) P =ᵐ[volume] fun τ : ℍ => conj (P τ)
    simpa only [ContinuousLinearEquiv.coe_coe, starL_apply, RCLike.star_def] using
      ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap.coeFn_compLpL P)
  filter_upwards [hC, Lp.coeFn_compMeasurePreserving μ
    (nativeMirror_measurePreserving σ hσ)] with τ hCτ hPτ
  exact hCτ.trans (congrArg conj hPτ)

/-- The same operation preserves the original essential-supremum norm. -/
theorem norm_nativeMirrorAmbient (σ : ℍ ≃ₜ ℍ)
    (hσ : ∀ τ : ℍ, (σ τ : ℂ) = -conj (τ : ℂ)) (μ : Ambient) :
    ‖nativeMirrorAmbient σ hσ μ‖ = ‖μ‖ := by
  let P : Ambient := Lp.compMeasurePreserving σ (nativeMirror_measurePreserving σ hσ) μ
  have hnorm : ∀ᵐ τ : ℍ ∂volume, ‖nativeMirrorAmbient σ hσ μ τ‖ = ‖P τ‖ := by
    filter_upwards [nativeMirrorAmbient_coe_ae σ hσ μ,
      Lp.coeFn_compMeasurePreserving μ (nativeMirror_measurePreserving σ hσ)]
      with τ hR hP
    rw [hR, hP, Complex.norm_conj]
    rfl
  calc
    ‖nativeMirrorAmbient σ hσ μ‖ = ‖P‖ :=
      le_antisymm (Lp.norm_le_norm_of_ae_le (hnorm.mono fun _ h => h.le))
        (Lp.norm_le_norm_of_ae_le (hnorm.mono fun _ h => h.ge))
    _ = ‖μ‖ := (Lp.compMeasurePreservingₗᵢ ℂ σ
      (nativeMirror_measurePreserving σ hσ)).norm_map μ

/-- The supplied source deck relation preserves the actual native compatibility equations. -/
theorem nativeMirrorAmbient_mem_compatible {Γ Γσ : Subgroup Deck}
    (σ : ℍ ≃ₜ ℍ) (hσ : ∀ τ : ℍ, (σ τ : ℂ) = -conj (τ : ℂ))
    (hs : ∀ γ ∈ Γσ, ∃ γ₀ ∈ Γ, ∀ τ : ℍ, σ (γ • τ) = γ₀ • σ τ)
    (μ : Space Γ) : nativeMirrorAmbient σ hσ μ.val ∈ compatibleSubmodule Γσ := by
  apply (mem_compatibleSubmodule_iff _).mpr
  intro γ hγ
  obtain ⟨γ₀, hγ₀, hrel⟩ := hs γ hγ
  have hμ := (mem_compatibleSubmodule_iff μ.val).mp μ.property γ₀ hγ₀
  have hphase (τ : ℍ) : phase γ τ = conj (phase γ₀ (σ τ)) := by
    simpa only [phase, denominator, hσ] using
      fixedBersReflection_mobius_phase σ hσ hrel τ.im_pos
  filter_upwards [nativeMirrorAmbient_coe_ae σ hσ μ.val,
    (measurePreserving_deck γ).quasiMeasurePreserving.ae
      (nativeMirrorAmbient_coe_ae σ hσ μ.val),
    (nativeMirror_measurePreserving σ hσ).quasiMeasurePreserving.ae hμ]
      with τ hR hRγ hμτ
  rw [hR, hRγ, hμτ, map_mul, ← hphase τ, hrel τ]

/-- The existing mirror acts on every actual compatible coefficient direction. -/
def nativeMirrorDirection {Γ Γσ : Subgroup Deck}
    (σ : ℍ ≃ₜ ℍ) (hσ : ∀ τ : ℍ, (σ τ : ℂ) = -conj (τ : ℂ))
    (hs : ∀ γ ∈ Γσ, ∃ γ₀ ∈ Γ, ∀ τ : ℍ, σ (γ • τ) = γ₀ • σ τ) :
    Space Γ →L⋆[ℂ] Space Γσ :=
  ((nativeMirrorAmbient σ hσ).domRestrict (compatibleSubmodule Γ)).codRestrict
    (compatibleSubmodule Γσ) (nativeMirrorAmbient_mem_compatible σ hσ hs)

/-- The compatible restriction retains exactly the same ambient class. -/
theorem nativeMirrorDirection_val {Γ Γσ : Subgroup Deck}
    (σ : ℍ ≃ₜ ℍ) (hσ : ∀ τ : ℍ, (σ τ : ℂ) = -conj (τ : ℂ))
    (hs : ∀ γ ∈ Γσ, ∃ γ₀ ∈ Γ, ∀ τ : ℍ, σ (γ • τ) = γ₀ • σ τ)
    (μ : Space Γ) :
    (nativeMirrorDirection σ hσ hs μ).val = nativeMirrorAmbient σ hσ μ.val := rfl

/-- On the full original ball, the native direction operator is the already selected source reflection. -/
theorem nativeMirrorDirection_fromSourceGamma {Γ Γσ : Subgroup Deck}
    (σ : ℍ ≃ₜ ℍ) (hσ : ∀ τ : ℍ, (σ τ : ℂ) = -conj (τ : ℂ))
    (hs : ∀ γ ∈ Γσ, ∃ γ₀ ∈ Γ, ∀ τ : ℍ, σ (γ • τ) = γ₀ • σ τ)
    (ν : Ball Γ) :
    (fromSourceGamma (fixedBersReflectionGamma σ hσ hs (toSourceGamma ν))).val =
      nativeMirrorDirection σ hσ hs ν.val := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [fromSourceGamma_coe_ae
      (fixedBersReflectionGamma σ hσ hs (toSourceGamma ν)),
    nativeMirrorAmbient_coe_ae σ hσ ν.val.val] with τ hsrc hnative
  rw [nativeMirrorDirection_val, hsrc, hnative]
  change conj (planeRepresentative ν.val.val (-conj (τ : ℂ))) = conj (ν.val.val (σ τ))
  rw [← hσ τ, planeRepresentative_coe]

/-- The original selected mirror supplies the native operator without an additional reflection choice. -/
def originalMirrorNativeDirection
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (hΓ : IsFuchsian Γ) :
    letI := R.toRiemannAtlas.toChartedSpace
    let E := bsu24_mirror_group hΓ (s27g_actsFreely hp)
    Space Γ →L⋆[ℂ] Space (Classical.choose E) := by
  classical
  letI := R.toRiemannAtlas.toChartedSpace
  let E := bsu24_mirror_group hΓ (s27g_actsFreely hp)
  let Eσ := Classical.choose_spec E
  let σ := Classical.choose Eσ
  let hs := Classical.choose_spec Eσ
  exact nativeMirrorDirection σ hs.2.2.1 hs.2.2.2.1

/-- Every native direction of the original selected mirror has the required actual representative. -/
theorem originalMirrorNativeDirection_coe_ae
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (hΓ : IsFuchsian Γ) (μ : Space Γ) :
    letI := R.toRiemannAtlas.toChartedSpace
    let E := bsu24_mirror_group hΓ (s27g_actsFreely hp)
    let Eσ := Classical.choose_spec E
    let σ := Classical.choose Eσ
    (originalMirrorNativeDirection R hp hΓ μ).val =ᵐ[volume]
      fun τ : ℍ => conj (μ.val (σ τ)) := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let E := bsu24_mirror_group hΓ (s27g_actsFreely hp)
  let Eσ := Classical.choose_spec E
  let σ := Classical.choose Eσ
  let hs := Classical.choose_spec Eσ
  exact nativeMirrorAmbient_coe_ae σ hs.2.2.1 μ.val

end LowDimensionalTopology.Geometry.Teichmuller.SourceDiscReflection
