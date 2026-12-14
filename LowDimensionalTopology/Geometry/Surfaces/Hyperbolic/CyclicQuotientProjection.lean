module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.EmbeddedDeltaCollar
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CoveringProjectionLength

/-!
# The actual projection from an original cyclic quotient

The cyclic quotient uses the entire original covering disc and its given
subgroup. Its projection to the original surface is analytic and preserves
original-atlas rectifiability and every full BV path length.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}

/-- Send an actual cyclic orbit in the whole covering disc to its original
surface point. -/
def HyperbolicSurfaceModel.cyclicQuotientProjection
    (M : HyperbolicSurfaceModel R) (f : M.group) :
    C(MobiusDomainQuotient (M.cyclicQuotientDomain f), X) where
  toFun := Quotient.lift M.discCover (by
    intro x y hxy
    obtain ⟨g, hg⟩ := hxy
    apply congrArg M.homeomorph.symm
    apply Quotient.sound
    refine ⟨⟨g.val, (Subgroup.zpowers_le.mpr f.property) g.property⟩, ?_⟩
    apply Subtype.ext
    exact congrArg Subtype.val hg)
  continuous_toFun := M.discCover_covering.continuous.quotient_lift _

/-- The cyclic projection commutes with the actual original disc covers. -/
theorem HyperbolicSurfaceModel.cyclicQuotientProjection_discCover
    (M : HyperbolicSurfaceModel R) (f : M.group) (z : extendedUnitDisc) :
    M.cyclicQuotientProjection f ((M.cyclicQuotientModel f).discCover z) =
      M.discCover z := rfl

/-- The same projection commutes with the prescribed half-plane covers. -/
theorem HyperbolicSurfaceModel.cyclicQuotientProjection_halfPlaneCover
    (M : HyperbolicSurfaceModel R) (f : M.group) (z : ℍ) :
    M.cyclicQuotientProjection f ((M.cyclicQuotientModel f).halfPlaneCover z) =
      M.halfPlaneCover z := rfl

/-- Every original point has an actual cyclic-quotient preimage. -/
theorem HyperbolicSurfaceModel.cyclicQuotientProjection_surjective
    (M : HyperbolicSurfaceModel R) (f : M.group) :
    Function.Surjective (M.cyclicQuotientProjection f) := by
  intro x
  obtain ⟨z, hz⟩ := M.discCover_surjective x
  exact ⟨(M.cyclicQuotientModel f).discCover z, hz⟩

/-- The cyclic projection is analytic in the given quotient and original
surface atlases. -/
theorem HyperbolicSurfaceModel.cyclicQuotientProjection_analytic
    (M : HyperbolicSurfaceModel R) (f : M.group) :
    RiemannAnalyticMap (M.cyclicQuotientSurface f).toRiemannAtlas
      R.toRiemannAtlas (M.cyclicQuotientProjection f) := by
  let N := M.cyclicQuotientModel f
  exact RiemannAnalyticMap.of_comp_surjective_localHomeomorph N.discCover_analytic
    N.discCover_covering.isLocalHomeomorph N.discCover_surjective
    (M.cyclicQuotientProjection f).continuous M.discCover_analytic

/-- The cyclic projection is locally a homeomorphism in the original
topologies, obtained from the two actual disc covering maps. -/
theorem HyperbolicSurfaceModel.cyclicQuotientProjection_isLocalHomeomorph
    (M : HyperbolicSurfaceModel R) (f : M.group) :
    IsLocalHomeomorph (M.cyclicQuotientProjection f) := by
  let N := M.cyclicQuotientModel f
  have hp : IsLocalHomeomorph ((M.cyclicQuotientProjection f) ∘ N.discCover) :=
    M.discCover_covering.isLocalHomeomorph
  have hlocal : IsLocalHomeomorphOn (M.cyclicQuotientProjection f)
      (N.discCover '' Set.univ) := hp.isLocalHomeomorphOn.of_comp_right
        N.discCover_covering.isLocalHomeomorph.isLocalHomeomorphOn
  apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
  simpa only [Set.image_univ, N.discCover_surjective.range_eq] using hlocal

/-- A continuous cyclic-quotient path is rectifiable in its actual native
atlas exactly when its original projection is rectifiable. -/
theorem HyperbolicSurfaceModel.cyclicQuotientProjection_rectifiable_iff
    (M : HyperbolicSurfaceModel R) (f : M.group)
    (α : C(I, MobiusDomainQuotient (M.cyclicQuotientDomain f))) :
    (M.cyclicQuotientSurface f).toRiemannAtlas.IsRectifiableCurve α ↔
      R.toRiemannAtlas.IsRectifiableCurve ((M.cyclicQuotientProjection f).comp α) :=
  rectifiable_iff_of_halfPlaneCover_square M (M.cyclicQuotientModel f)
    (M.cyclicQuotientProjection f) (fun _ => rfl) α

/-- Both original-atlas full path lengths are computed by the same actual
BV lift, including repeated traversal and singular parameters. -/
theorem HyperbolicSurfaceModel.cyclicQuotientProjection_rectifiableCurveLength
    (M : HyperbolicSurfaceModel R) (f : M.group)
    (α : C(I, MobiusDomainQuotient (M.cyclicQuotientDomain f)))
    (hN : (M.cyclicQuotientSurface f).toRiemannAtlas.IsRectifiableCurve α)
    (hM : R.toRiemannAtlas.IsRectifiableCurve ((M.cyclicQuotientProjection f).comp α)) :
    (M.cyclicQuotientModel f).rectifiableCurveLength ⟨α, hN⟩ =
      M.rectifiableCurveLength ⟨(M.cyclicQuotientProjection f).comp α, hM⟩ :=
  rectifiableCurveLength_eq_of_halfPlaneCover_square M (M.cyclicQuotientModel f)
    (M.cyclicQuotientProjection f) (fun _ => rfl) α hN hM

end LowDimensionalTopology.Geometry.Surfaces
