/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffIsometricReflection
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.AxisRegionOrientation
public import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R}

/-- A continuous increasing full-period arclength clock reaches every
native real parameter. No smoothness or absolute continuity is assumed. -/
theorem arclength_clock_surjective {L : ℝ} (hL : 0 < L) {κ : ℝ → ℝ}
    (hκc : Continuous κ) (hκm : StrictMono κ)
    (hκperiod : ∀ t, κ (t + 1) = κ t + L) : Function.Surjective κ := by
  let F : CircleDeg1Lift :=
    { toOrderHom := ⟨fun t => κ t / L, fun s t h => div_le_div_of_nonneg_right (hκm.monotone h) hL.le⟩
      map_add_one' := fun t => by
        change κ (t + 1) / L = κ t / L + 1
        rw [hκperiod, add_div, div_self hL.ne'] }
  intro y
  obtain ⟨t, ht⟩ := F.continuous_iff_surjective.mp (hκc.div_const L) (y / L)
  exact ⟨t, (div_left_inj₀ hL.ne').mp ht⟩

/-- Any two actual native arclength lifts of the original feet compute the
same full original BV displacement modulo its entire original period. -/
theorem originalCuffSignedDisplacement_of_native_arclength_feet
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {γ : ℝ → ℍ} {κ : ℝ → ℝ}
    (hγ : IsHGeodesicParam γ) (hκc : Continuous κ) (hκm : StrictMono κ)
    (hproj : ∀ t, M.halfPlaneCover (γ (κ t)) = q.curve t)
    (hperiod : ∀ t, κ (t + 1) = κ t + q.length.toReal)
    (c₀ c₁ : range q.curve) (s₀ s₁ : ℝ)
    (hc₀ : M.halfPlaneCover (γ s₀) = c₀.val)
    (hc₁ : M.halfPlaneCover (γ s₁) = c₁.val) :
    originalCuffSignedDisplacement q hq c₀ c₁ = ((s₁ - s₀ : ℝ) : AddCircle q.length.toReal) := by
  have hsurj := arclength_clock_surjective q.length_toReal_pos hκc hκm hperiod
  obtain ⟨t₀, ht₀⟩ := hsurj s₀
  obtain ⟨t₁, ht₁⟩ := hsurj s₁
  have hp₀ : q.curve t₀ = c₀.val := by rw [← hproj, ht₀]; exact hc₀
  have hp₁ : q.curve t₁ = c₁.val := by rw [← hproj, ht₁]; exact hc₁
  have h₀ := originalCuffLengthCoordinate_coe_of_arclength_parameter
    q hq hγ hκc hκm hproj hperiod c₀ t₀ hp₀
  have h₁ := originalCuffLengthCoordinate_coe_of_arclength_parameter
    q hq hγ hκc hκm hproj hperiod c₁ t₁ hp₁
  rw [ht₀] at h₀
  rw [ht₁] at h₁
  unfold originalCuffSignedDisplacement
  simp only [AddCircle.coe_sub]
  rw [h₁, h₀, ← AddCircle.coe_sub]
  congr 1
  ring

/-- The actual full original BV phase is the normalized native signed
arclength difference of any two genuine lifted feet. -/
theorem originalCuffTwistPhase_of_native_arclength_feet
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {γ : ℝ → ℍ} {κ : ℝ → ℝ}
    (hγ : IsHGeodesicParam γ) (hκc : Continuous κ) (hκm : StrictMono κ)
    (hproj : ∀ t, M.halfPlaneCover (γ (κ t)) = q.curve t)
    (hperiod : ∀ t, κ (t + 1) = κ t + q.length.toReal)
    (c₀ c₁ : range q.curve) (s₀ s₁ : ℝ)
    (hc₀ : M.halfPlaneCover (γ s₀) = c₀.val)
    (hc₁ : M.halfPlaneCover (γ s₁) = c₁.val) :
    originalCuffTwistPhase q hq c₀ c₁ =
      Circle.exp (2 * Real.pi / q.length.toReal * (s₁ - s₀)) := by
  rw [originalCuffTwistPhase,
    originalCuffSignedDisplacement_of_native_arclength_feet
      q hq hγ hκc hκm hproj hperiod c₀ c₁ s₀ s₁ hc₀ hc₁, AddCircle.toCircle_apply_mk]

/-- In a genuine positive normalizer, the original BV phase is the
logarithmic ratio of the actual normalized foot heights. The original
parametrization may have any continuous strictly increasing arclength clock. -/
theorem originalCuffTwistPhase_of_normalized_native_feet
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (n : GL (Fin 2) ℝ) (hn : 0 < n.val.det) {κ : ℝ → ℝ}
    (hκc : Continuous κ) (hκm : StrictMono κ)
    (hproj : ∀ t, M.halfPlaneCover (normalizerGeodesic n (κ t)) = q.curve t)
    (hperiod : ∀ t, κ (t + 1) = κ t + q.length.toReal)
    (c₀ c₁ : range q.curve) (p₀ p₁ : ℍ)
    (hz₀ : (n • p₀).re = 0) (hz₁ : (n • p₁).re = 0)
    (hc₀ : M.halfPlaneCover p₀ = c₀.val) (hc₁ : M.halfPlaneCover p₁ = c₁.val) :
    originalCuffTwistPhase q hq c₀ c₁ =
      Circle.exp (2 * Real.pi / q.length.toReal *
        (Real.log (n • p₁).im - Real.log (n • p₀).im)) := by
  apply originalCuffTwistPhase_of_native_arclength_feet q hq
    ⟨normalizerGeodesic_isometry n hn, normalizerGeodesic_isHLine n hn⟩
    hκc hκm hproj hperiod c₀ c₁ (Real.log (n • p₀).im) (Real.log (n • p₁).im)
  · rw [normalizerGeodesic_parameter n p₀ hz₀]
    exact hc₀
  · rw [normalizerGeodesic_parameter n p₁ hz₁]
    exact hc₁

end LowDimensionalTopology.Geometry.Surfaces
