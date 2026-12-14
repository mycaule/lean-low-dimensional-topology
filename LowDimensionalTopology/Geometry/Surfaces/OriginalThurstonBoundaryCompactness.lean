/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.ProjectiveSpectrumCompactness
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.MaximalFillingIntersection
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FiniteFillingIntersectionLength
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.GeometricIntersectionLengthUpper
public import LowDimensionalTopology.Geometry.Surfaces.OriginalThurstonBoundary

/-! Compactness of the projective intersection closure from two geometric length estimates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Surfaces


variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hR : R.HasGenus g)
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hR)
local notation "C₀" => EssentialSimpleCircle X
local notation "A₀" => EssentialSimpleFreeClass X
local notation "ι" => geometricIntersectionNumber R hg hR hGeom
variable (M : HyperbolicSurfaceModel R.toRiemannSurface)
local notation "G₀" => OriginalClosedGeodesic M

theorem compact_originalThurstonBoundary_of_intersection_bound
    (hupper : ∀ b : A₀, ∃ C : ℝ, 0 ≤ C ∧ ∀ q : G₀,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) →
      ∀ c : C₀, range c.val = range q.curve →
        (ι c.freeClass b : ℝ) ≤ C * q.length.toReal) :
    IsCompact (originalThurstonBoundary R hg hR hGeom) := by
  obtain ⟨F, _, D, _, hD⟩ := exists_finite_geodesic_intersection_length_bound R hg hR hGeom M
  apply compact_projective_closure_of_testMass F EssentialSimpleCircle.freeClass
    (intersectionSpectrum R hg hR hGeom)
  intro b
  obtain ⟨C, hc, h⟩ := hupper b
  refine ⟨C * D, ?_⟩
  intro a
  obtain ⟨q, c, hq, he, rfl⟩ := choose_simple_representative R hg hR M a
  have hx := (h q hq c he).trans (mul_le_mul_of_nonneg_left (hD q hq c he) hc)
  rw [← mul_assoc, Nat.cast_sum] at hx
  exact hx

/-- The full projective intersection boundary of the original closed surface is compact. -/
theorem isCompact_originalThurstonBoundary :
    IsCompact (originalThurstonBoundary R hg hR hGeom) :=
  compact_originalThurstonBoundary_of_intersection_bound R hg hR hGeom
    (R.hyperbolicOfGenusGeTwo hg hR).model
    (exists_geometricIntersectionNumber_le_geodesic_length R hg hR hGeom _)

end LowDimensionalTopology.Geometry.Surfaces
