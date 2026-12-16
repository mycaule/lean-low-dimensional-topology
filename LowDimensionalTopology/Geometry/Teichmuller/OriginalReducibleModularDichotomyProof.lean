module

public import LowDimensionalTopology.Geometry.Teichmuller.SelfTeichmullerIrreducible
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHyperbolicSelfTeichmuller
public import LowDimensionalTopology.Geometry.Teichmuller.EllipticPeriodicRepresentative
public import LowDimensionalTopology.Geometry.Teichmuller.NativeModularDisplacementTypes
public import LowDimensionalTopology.Geometry.Surfaces.AdmissibleReduction
public import Mathlib.GroupTheory.OrderOfElement

/-! The original reducible nonperiodic modular dichotomy from actual quadratic dynamics. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC NativeMinimizers

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)

/-- No genuine QC representative of a reducible original homotopy class
has a positive attained modular displacement. -/
theorem not_isHyperbolic_of_isReducible
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    ∀ (f : X ≃ₜ X), IsReducible f → ∀ a : SourceQCModular.Aut X,
      ContinuousMap.Homotopic (ContinuousMap.ofClass f) (SourceQCModular.continuousMap a) →
        ¬ IsHyperbolic R (SourceQCModular.mk a) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  dsimp only
  intro f hred a hfa hhyper
  obtain ⟨σ, h, q, k, hk, hh, hha⟩ :=
    exists_normalized_self_teichmuller_of_isHyperbolic R hg hgenus a hhyper
  have hfh : ContinuousMap.Homotopic (ContinuousMap.ofClass f) (ContinuousMap.ofClass h) :=
    hfa.trans hha.symm
  exact selfTeichmuller_not_isReducible σ.surface hg hgenus q hh hk
    ((isReducible_congr hfh).mp hred)

/-- The exact original reducible nonperiodic dichotomy, for all original
positive homeomorphisms and every genuine QC representative of their class. -/
theorem originalReducibleModularDichotomy_proved (g : ℕ) :
    1 < g → R.HasGenus g →
      let := R.toRiemannAtlas.toChartedSpace
      let := R.toRiemannAtlas.isManifold
      ∀ f : X ≃ₜ X, LiZhongQC.IsOrientationPreservingRS f → IsReducible f →
        (¬ ∃ h : X ≃ₜ X,
          LiZhongQC.IsOrientationPreservingRS h ∧ IsOfFinOrder h ∧
            ContinuousMap.Homotopic (ContinuousMap.ofClass f) (ContinuousMap.ofClass h)) →
        ∀ q : SourceQCModular.Aut X,
          ContinuousMap.Homotopic (ContinuousMap.ofClass f) (SourceQCModular.continuousMap q) →
          NativeMinimizers.IsParabolic R (SourceQCModular.mk q) ∨
            NativeMinimizers.IsPseudoHyperbolic R (SourceQCModular.mk q) := by
  intro hg hgenus
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  dsimp only
  intro f _hpositive hred hnonperiodic a hfa
  rcases modular_displacement_type_cases R (SourceQCModular.mk a) with
    he | hp | hh | hs
  · obtain ⟨h, hpositive, hperiodic, hah⟩ :=
      exists_positive_periodic_of_isElliptic R hg hgenus a he
    exact False.elim (hnonperiodic ⟨h, hpositive, hperiodic, hfa.trans hah⟩)
  · exact Or.inl hp
  · exact False.elim (not_isHyperbolic_of_isReducible R hg hgenus f hred a hfa hh)
  · exact Or.inr hs

end LowDimensionalTopology.Geometry.Teichmuller
