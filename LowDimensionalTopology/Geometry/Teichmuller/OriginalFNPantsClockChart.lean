/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNStandardSeamGerms
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPositiveAmbientChart
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsMarkingInputs

/-! One positive ambient comparison per piece supplies its three actual
circle clocks. All subsequent restrictions use that same comparison. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R}

/-- A single chart together with the literal closed-core comparison and
its three clocks, chosen before any seam is considered. -/
structure OriginalPantsClockChart (U : Set X) (q : Fin 3 → OriginalClosedGeodesic M)
    (ht : ∀ i, range (q i).curve ⊆ closure U) where
  core : closure U ≃ₜ pantsClosedPlanarRegion
  chart : OpenPartialHomeomorph X ℂ
  source : closure U ⊆ chart.source
  agreement : ∀ z : closure U, chart z.val = (core z).val
  closed : chart.IsImage (closure U) pantsClosedPlanarRegion
  inside : chart.IsImage U pantsPlanarRegion
  positive : PositiveRiemannAmbientChart R chart
  clock : ∀ i, Circle ≃ₜ range (originalPantsCuffParameter U (q i) (ht i))
  square : ∀ i v, core (clock i v).val = pantsBoundaryClock i v

variable {U : Set X} {q : Fin 3 → OriginalClosedGeodesic M}
    {ht : ∀ i, range (q i).curve ⊆ closure U}

/-- The given whole labelled ambient comparison suffices to construct
all the clocks and to prove the local orientation of the actual chart. -/
theorem OriginalPositivePantsComparison.clockChart
    (h : OriginalPositivePantsComparison R U (fun i => range (q i).curve))
    (ht : ∀ i, range (q i).curve ⊆ closure U) :
    Nonempty (OriginalPantsClockChart U q ht) := by
  obtain ⟨C, Φ, G, hG, hsrc, he, _htgt, hcl, hop, hsq, hp, hl⟩ := h
  choose κ hκ using fun i => exists_original_pants_core_clock U (q i) (ht i) C i (hl i)
  exact ⟨⟨C, Φ, hsrc, he, hcl, hop,
    positiveSphereEmbedding_positiveRiemannAmbientChart R G hG hp Φ hsq, κ, hκ⟩⟩

namespace OriginalPantsClockChart
variable (P : OriginalPantsClockChart U q ht)

/-- The same clock in the ambient trace subspace. -/
def ambientClock (i : Fin 3) : Circle ≃ₜ range (q i).curve :=
  (P.clock i).trans (originalPantsCuffTraceHomeomorph U (q i) (ht i))

theorem ambientClock_square (i : Fin 3) (v : Circle) :
    (P.ambientClock i v).val ∈ P.chart.source ∧
      P.chart (P.ambientClock i v).val = (pantsBoundaryClock i v).val :=
  original_pants_ambient_clock U (q i) (ht i) P.core i (P.clock i) (P.square i)
    P.chart P.source P.agreement v

end OriginalPantsClockChart

end LowDimensionalTopology.Geometry.Teichmuller
