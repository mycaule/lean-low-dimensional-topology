module
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Double.BoundaryDoubleOpen
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-! The actual positive sheet is a section of the literal fold. Every original loop is therefore
the fold of its own inclusion in that sheet, giving surjectivity of the actual induced
fundamental-group map, including at boundary basepoints. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces

variable {X : Type*} [TopologicalSpace X] (B : Set X)

/-- The literal positive sheet includes every original point, including the
retained boundary, into the same topological double. -/
def boundaryDoublePositiveSheet : C(X, BoundaryDouble X B) :=
  ⟨fun x => Quotient.mk (boundaryDoubleSetoid X B) (true, x),
    continuous_quot_mk.comp (continuous_const.prodMk continuous_id)⟩

/-- The actual sheet-forgetting fold on the same double. -/
def boundaryDoubleFold : C(BoundaryDouble X B, X) :=
  ⟨boundaryDoubleBase, boundaryDoubleBase_continuous⟩

/-- Every original loop is the fold of that very loop included in the positive
sheet. This is actual surjectivity of the induced fundamental-group map. -/
theorem boundaryDoubleFold_fundamentalGroup_surjective (x : X) :
    Function.Surjective
      (FundamentalGroup.map (boundaryDoubleFold B) (boundaryDoublePositiveSheet B x)) := by
  intro a
  refine ⟨FundamentalGroup.map (boundaryDoublePositiveSheet B) x a, ?_⟩
  apply CategoryTheory.End.ext
  change (a.asHom.map (boundaryDoublePositiveSheet B)).map (boundaryDoubleFold B) = a.asHom
  induction a.asHom using Quotient.inductionOn with
  | h γ =>
    change Path.Homotopic.Quotient.mk
      ((γ.map (boundaryDoublePositiveSheet B).continuous).map (boundaryDoubleFold B).continuous) =
        Path.Homotopic.Quotient.mk γ
    apply congrArg Path.Homotopic.Quotient.mk
    ext t
    rfl

end LowDimensionalTopology.Geometry.Surfaces
