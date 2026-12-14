module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SimpleClosedGeodesicRepresentatives
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedSimpleGeodesicRepresentative
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalCircleDichotomyConsumers

/-!
# Original-surface consumers of simple geodesic representatives

The actual full-period representative theorem supplies the simple-geodesic
input to the existing marked-target and irreducible-length conclusions.
The independent cardinality and simultaneous straightening assumptions of
the latter conclusion remain explicit.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

/-- A simple geodesic on the same marked target has the original marked
length and the unique geometric image of its full free homotopy class. -/
theorem exists_marked_simple_geodesic_on_original_target
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (m : MarkedRiemannSurface.{0, 0} R) (c : EssentialSimpleCircle X) :
    ∃ q : OriginalClosedGeodesic (m.geodesicLengthModel R hg hgenus),
      LiZhongQC.FreelyHomotopic
        (circleRepresentativeLoop (c.mapHomeomorph m.marking.toHomeomorph).val) q.toLoop ∧
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → m.carrier) ∧
      markedGeodesicLength R hg hgenus (circleRepresentativeLoop c.val)
        (TeichmullerSpace.mk m) = q.length.toReal ∧
      ∀ r : OriginalClosedGeodesic (m.geodesicLengthModel R hg hgenus),
        LiZhongQC.FreelyHomotopic
          (circleRepresentativeLoop (c.mapHomeomorph m.marking.toHomeomorph).val) r.toLoop →
        Set.range r.curve = Set.range q.curve :=
  exists_marked_simple_geodesic R hg hgenus m c
    (simpleClosedGeodesicRepresentatives m.surface g (m.geodesicLengthModel R hg hgenus))

end LowDimensionalTopology.Geometry.Teichmuller

namespace LowDimensionalTopology.Geometry.Surfaces

/-- The original maximal dilatation has the full-period simple-geodesic
lower bound under the independent cardinality and simultaneous straightening
inputs. -/
theorem irreducible_maximalDilatation_rpow_lower_of_straightening
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (hCard : LowDimensionalTopology.Unproved.Surfaces.ClosedDecomposingSystemCardinalities
      R hg hgenus M)
    (hStraight : LowDimensionalTopology.Unproved.Surfaces.SimultaneousAdmissibleCurveStraightening
      R g)
    (f : X ≃ₜ X)
    (hf : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsQCRS f)
    (hirred : IsIrreducible f) (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    let := R.toRiemannAtlas.toChartedSpace
    (shortClosedGeodesicCutoff / q.length.toReal) ^ (1 / ((3 * g - 3 : ℕ) : ℝ)) ≤
      (LiZhongQC.maxDilatationRS f).toReal :=
  irreducible_maximalDilatation_rpow_lower R hg hgenus M
    (simpleClosedGeodesicRepresentatives R g M) hCard hStraight f hf hirred q hq

end LowDimensionalTopology.Geometry.Surfaces
