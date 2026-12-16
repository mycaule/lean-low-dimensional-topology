/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses Wu Xiaobin's Li-Zhong-QC-formalization, fixed commit
1c0d5473c020b66ed5106331a38a61536760b9b2 (Apache-2.0), through its public
anticonformal-involution predicate; see THIRD_PARTY_NOTICES.md.
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.PantsNielsenExtension
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicArcs
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.Atlas
public import LowDimensionalTopology.External.LiZhongQC.Ch09.S31_FiniteType
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.UnitInterval

/-!
# A reflection of the original pants in its own extension

The intrinsic cuffs, closed seams and endpoint angles belong to the same
chosen-lift Nielsen extension. Its actual kernel identification couples the
reflection on the original open pants with the reflection on the intrinsic
closed kernel. The ambient closure of the original open subset is not used.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces

/-- Two regular germs enter the given arc and cuff traces with intrinsic
right angle. Their derivatives in an actual chart are explicitly nonzero. -/
def HasRegularOrthogonalInwardGerms
    {X : Type} [TopologicalSpace X] (R : RiemannSurface X)
    (A L : Set X) (x : X) : Prop :=
  ∃ (α β : ℝ → X) (g : OpenPartialHomeomorph X ℂ) (v w : ℂ),
    g ∈ R.charts ∧ x ∈ g.source ∧ α 0 = x ∧ β 0 = x ∧
    ContinuousAt α 0 ∧ ContinuousAt β 0 ∧
    HasDerivAt (fun t : ℝ => g (α t)) v 0 ∧
    HasDerivAt (fun t : ℝ => g (β t)) w 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
    riemannIntrinsicCurveAngle R.toRiemannAtlas x α β 0 = Real.pi / 2 ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo (0 : ℝ) ε, α t ∈ A ∧ β t ∈ L

end LowDimensionalTopology.Geometry.Surfaces
