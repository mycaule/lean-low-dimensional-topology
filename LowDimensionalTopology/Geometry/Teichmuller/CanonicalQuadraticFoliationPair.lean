/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalQuadraticMeasuredFoliation
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalQuadraticTransverseMeasureExistenceProof

/-! Canonical horizontal and vertical measured foliations of a nonzero holomorphic differential. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal


variable {X : Type} [TopologicalSpace X]

/-- Both measures exist on the original carrier, with no extra existence inputs. -/
theorem exists_canonicalQuadraticMeasuredFoliation_pair_proved (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0) :
    ∃ F G : SingularMeasuredFoliation R,
      IsHorizontalFoliationAtlasOf R q F.atlas ∧
        HasCanonicalQuadraticTransverseMeasure R q F.atlas F.transverse ∧
          F.IsNondegenerate ∧
            IsHorizontalFoliationAtlasOf R (-q) G.atlas ∧
              HasCanonicalQuadraticTransverseMeasure R (-q) G.atlas G.transverse ∧
                G.IsNondegenerate :=
  exists_canonicalQuadraticMeasuredFoliation_pair R q hq
    (canonicalQuadraticTransverseMeasureExistence_proved R q)
    (canonicalQuadraticTransverseMeasureExistence_proved R (-q))


end LowDimensionalTopology.Geometry.Teichmuller
