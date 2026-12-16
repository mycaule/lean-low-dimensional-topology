/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.SourceMetricInterpolation
public import LowDimensionalTopology.Geometry.Teichmuller.SourceFiniteEuclideanCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.FiniteCyclicInterpolationFixedPoint
public import LowDimensionalTopology.Geometry.Teichmuller.FixedPointConformalRealization

/-! The original cyclic Nielsen realization is reduced solely to the
finite-dimensional prime-order fixed-point theorem. The actual QC metric,
action, marked surface, homotopies and faithful analytic representation
are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

universe u
variable {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)

/-- The original modular action as a homomorphism to actual homeomorphisms. -/
def sourceModularHomeomorph :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    let := R.t2Space
    let := R.connectedSpace
    let := R.compactSpace
    let := QCBookMetric.metricSpace hg (R.hasSourceGenus hR)
    SourceQCModular.ModularGroup X →* (TeichSpace X ≃ₜ TeichSpace X) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let := QCBookMetric.metricSpace hg (R.hasSourceGenus hR)
  refine
    { toFun := fun γ =>
        { toFun := fun p => γ • p
          invFun := fun p => γ⁻¹ • p
          left_inv := fun p => inv_smul_smul γ p
          right_inv := fun p => smul_inv_smul γ p
          continuous_toFun := (SourceQCModular.bookMetric_isometry hg
            (R.hasSourceGenus hR) γ).continuous
          continuous_invFun := (SourceQCModular.bookMetric_isometry hg
            (R.hasSourceGenus hR) γ⁻¹).continuous }
      map_one' := ?_
      map_mul' := ?_ }
  · apply Homeomorph.ext
    intro p
    exact one_smul (SourceQCModular.ModularGroup X) p
  · intro γ δ
    apply Homeomorph.ext
    intro p
    exact mul_smul γ δ p

/-- The unique metric paths are equivariant under every original class. -/
theorem sourceMetricInterpolation_equivariant :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    let := R.t2Space
    let := R.connectedSpace
    let := R.compactSpace
    let := QCBookMetric.metricSpace hg (R.hasSourceGenus hR)
    ∀ γ : SourceQCModular.ModularGroup X,
      (sourceMetricInterpolation R hg hR).Equivariant (sourceModularHomeomorph R hg hR γ) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let := QCBookMetric.metricSpace hg (R.hasSourceGenus hR)
  let := sourceQCMetric_proper R hg hR
  dsimp only
  intro γ
  exact (source_uniqueMetricInterpolation R hg hR).equivariant
    (sourceModularHomeomorph R hg hR γ)
    (SourceQCModular.bookMetric_isometry hg (R.hasSourceGenus hR) γ)

/-- The unchanged original QC space has a point fixed by every element of
any given finite cyclic subgroup, conditional only on the prime theorem. -/
theorem source_finiteCyclic_commonFixedPoint_of_primeOrder
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (hPrime : PrimeOrderFiniteDimensionalFixedPoint.{1})
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isManifold
    ∀ C : Subgroup (SourceQCModular.ModularGroup X), Finite C → IsCyclic C →
      ∃ p : TeichSpace X, ∀ c : C, c.val • p = p := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let := QCBookMetric.metricSpace hg (R.hasSourceGenus hR)
  dsimp only
  intro C hfinite hcyclic
  let : Finite C := hfinite
  let : IsCyclic C := hcyclic
  obtain ⟨e, he, hi⟩ := exists_sourceFiniteEuclideanCoordinates R hg hR
  have hcoords : HasFiniteEuclideanInjection (TeichSpace X) := ⟨6 * g - 6, e, he, hi⟩
  let ρ := (sourceModularHomeomorph R hg hR).comp C.subtype
  obtain ⟨p, hp⟩ := finiteCyclic_commonFixedPoint_of_primeOrder hPrime
    (sourceMetricInterpolation R hg hR)
    (TeichmullerSpace.toSource R (TeichmullerSpace.basePoint R)) hcoords ρ
    (fun c => sourceMetricInterpolation_equivariant R hg hR c.val)
  exact ⟨p, hp⟩

/-- The original finite cyclic Nielsen realization, with no geometric,
marking-coherence, contractibility, dimension or action premise remaining
besides the general prime-order fixed-point theorem. -/
theorem finiteCyclicNielsenRealization_of_primeOrder
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (hPrime : PrimeOrderFiniteDimensionalFixedPoint.{1}) :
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
                (M.markingMap.comp (SourceQCModular.continuousMap f)) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro g hg hR C hfinite hcyclic
  obtain ⟨p, hp⟩ := source_finiteCyclic_commonFixedPoint_of_primeOrder R hPrime
    hg hR C hfinite hcyclic
  exact NativeMinimizers.faithful_conformalRealization_of_commonFixedPoint R hg hR C p hp

end LowDimensionalTopology.Geometry.Teichmuller
