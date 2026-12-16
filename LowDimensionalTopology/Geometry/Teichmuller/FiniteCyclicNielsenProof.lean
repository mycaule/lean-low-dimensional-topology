/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CyclicColorObstruction
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.FreePrimeActionFiniteLabels
public import LowDimensionalTopology.Geometry.Teichmuller.FiniteCyclicNielsenFromPrimeFixedPoint

/-! Prime fixed points by finite color obstruction and coherent finite cyclic Nielsen realization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal

universe u

/-- Contractibility together with continuously separating finite real
coordinates excludes free actions of a group of prime order. -/
theorem primeOrderFiniteDimensionalFixedPoint_proved :
    PrimeOrderFiniteDimensionalFixedPoint.{u} := by
  rintro X _ _ ⟨k, e, he, hi⟩ p hp f hfp
  let : Fact p.Prime := ⟨hp⟩
  by_contra! hfree
  obtain ⟨_, L, hL, hnear⟩ :=
    Auxiliary.Topology.exists_finite_equivariant_labels_of_continuous_injective
      e he hi f hfp hfree
  exact CyclicChains.no_colors hfp L hL hnear

/-- The realization on the original surface carries the prescribed marking
and is faithful as a single group action. -/
theorem finiteCyclicNielsenRealization_proved
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ g : ℕ, 1 < g → R.HasGenus g →
      ∀ C : Subgroup (SourceQCModular.ModularGroup X), Finite C → IsCyclic C →
        ∃ (M : MarkedRiemannSurface.{0, 0} R)
          (ρ : C →* M.surface.toRiemannAtlas.analyticAutomorphismSubgroup),
          Function.Injective ρ ∧
            ∀ (c : C) (f : SourceQCModular.Aut X), SourceQCModular.mk f = c.val →
              ContinuousMap.Homotopic
                ((ContinuousMap.ofClass (ρ c).val).comp M.markingMap)
                (M.markingMap.comp (SourceQCModular.continuousMap f)) :=
  finiteCyclicNielsenRealization_of_primeOrder R primeOrderFiniteDimensionalFixedPoint_proved

end LowDimensionalTopology.Geometry.Teichmuller
