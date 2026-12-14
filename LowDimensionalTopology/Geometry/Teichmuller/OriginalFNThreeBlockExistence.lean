/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNTwistedTransversals
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNSimpleTransverseExistence
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAnnularPositivity
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNReferenceExistence
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicPositiveAnnulus

/-! Existence of the full marked family and proper embedding by actual
simple lengths, including the case of self-glued pants. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation


variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)

include hg hgenus in
/-- Every specified decomposition can be completed to the three blocks.
The twist uses the exact parametrized cuff at each index. -/
theorem OriginalFNRealization.exists_threeBlockData
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc) : Nonempty (OriginalFNThreeBlockData D₀) := by
  apply D₀.exists_threeBlockData_of_transversals R hg hgenus _
    (D₀.exists_simple_transverse_cuff R (Nat.lt_of_succ_le hg) hgenus)
  intro j
  obtain ⟨E⟩ := (D₀.cuff j).nonempty_positiveAnnularNeighborhood R (D₀.simple j)
  exact ⟨⟨E.map, E.closedEmbedding, E.openInterior, E.coreHeight, E.coreHeight_mem, E.core_eq⟩,
    originalFNPositiveAnnulus_of_positiveChart R E.map E.closedEmbedding E.positive⟩

variable {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R (Nat.lt_of_succ_le hg) e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))

/-- The prescribed number of simple free classes suffices, without any
input decomposition, transverse system, annulus or twist hypotheses. -/
theorem nativeFiniteLengthEmbedding_proved :
    Unproved.Teichmuller.NativeFiniteLengthEmbedding R hg hgenus hA hAlt := by
  let M : HyperbolicSurfaceModel R.toRiemannSurface :=
    (chosenCanonicalModel hA (MarkedRiemannSurface.refl R)).model
  obtain ⟨inc, ⟨D₀⟩⟩ := exists_original_fn_realization R hg hgenus M
  obtain ⟨T⟩ := D₀.exists_threeBlockData R hg hgenus
  exact nativeFiniteLengthEmbedding_of_threeBlockData R (Nat.lt_of_succ_le hg) hgenus hA hAlt D₀ T

/-- The entire marked spectrum is a proper embedding for the product
topology on the actual positive lengths. -/
theorem frickeMarkedLengthSpectrum_properEmbedding_proved :
    Topology.IsEmbedding (frickeMarkedLengthSpectrum R hg hgenus hA hAlt) ∧
      IsProperMap (frickeMarkedLengthSpectrum R hg hgenus hA hAlt) :=
  frickeMarkedLengthSpectrum_properEmbedding_of_nativeFiniteLengthEmbedding R hg hgenus hA hAlt
    (nativeFiniteLengthEmbedding_proved R hg hgenus hA hAlt)


end LowDimensionalTopology.Geometry.Teichmuller
