module

public import LowDimensionalTopology.External.LiZhongQC.Ch11.S36_Hamilton
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter02.Carriers
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter02.SurfaceMetric

@[expose] public section

open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry

open Hyperbolic Surfaces

variable {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}

theorem Surfaces.HyperbolicSurfaceModel.halfPlaneDeckGroup_countable
    (B : HyperbolicSurfaceModel R) : Countable B.halfPlaneDeckGroup := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  have hp : LiZhongQC.IsUniformization B.halfPlaneDeckGroup B.halfPlaneCover :=
    B.exists_halfPlaneCover_uniformization.choose_spec.2
  exact (LiZhongQC.h36p_countable (LiZhongQC.utm_x2_isFuchsian hp)).to_subtype

namespace GeodesicRigidity

theorem model_projectedCarrier_eq_iff_exists_deck (B : HyperbolicSurfaceModel R)
    (L M : HalfPlaneLine) :
    projectedCarrier B.halfPlaneCover L = projectedCarrier B.halfPlaneCover M ↔
      ∃ g : B.halfPlaneDeckGroup, (g • · : ℍ → ℍ) '' M.carrier = L.carrier := by
  let := B.halfPlaneDeckGroup_countable
  exact projectedCarrier_eq_iff_exists_translate B.halfPlaneCover_eq_iff_exists_deck
    (fun g : B.halfPlaneDeckGroup => isometry_smul ℍ g.val) L M

theorem model_projectedCarrier_eq_iff (B : HyperbolicSurfaceModel R) (L M : HalfPlaneLine) :
    projectedCarrier B.halfPlaneCover L = projectedCarrier B.halfPlaneCover M ↔
      ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℝ,
        (∀ z : ℍ, B.halfPlaneCover (A • z) = B.halfPlaneCover z) ∧
        (A • · : ℍ → ℍ) '' M.carrier = L.carrier := by
  rw [model_projectedCarrier_eq_iff_exists_deck B L M]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g.val, (B.mem_halfPlaneDeckGroup g.val).mp g.property, hg⟩
  · rintro ⟨A, hdeck, he⟩
    exact ⟨⟨A, (B.mem_halfPlaneDeckGroup A).mpr hdeck⟩, he⟩

theorem model_projectedCarrier_inter_countable_of_ne (B : HyperbolicSurfaceModel R)
    (L M : HalfPlaneLine)
    (hne : projectedCarrier B.halfPlaneCover L ≠ projectedCarrier B.halfPlaneCover M) :
    (projectedCarrier B.halfPlaneCover L ∩ projectedCarrier B.halfPlaneCover M).Countable := by
  let := B.halfPlaneDeckGroup_countable
  exact projectedCarrier_inter_countable_of_ne B.halfPlaneCover_eq_iff_exists_deck
    (fun g : B.halfPlaneDeckGroup => isometry_smul ℍ g.val) L M hne

theorem model_projectedCarrier_not_countable (B : HyperbolicSurfaceModel R) (L : HalfPlaneLine) :
    ¬ (projectedCarrier B.halfPlaneCover L).Countable := by
  let := B.halfPlaneDeckGroup_countable
  exact projectedCarrier_not_countable B.halfPlaneCover_eq_iff_exists_deck L

theorem model_parameterFiber_countable (B : HyperbolicSurfaceModel R)
    {γ : ℝ → ℍ} (hγ : Isometry γ) (p : X) :
    {t : ℝ | B.halfPlaneCover (γ t) = p}.Countable := by
  let := B.halfPlaneDeckGroup_countable
  exact parameterFiber_countable B.halfPlaneCover_eq_iff_exists_deck hγ p

theorem closedSurface_carriers_eq_iff_inter_not_countable (S : ClosedHyperbolicSurface X)
    (L M : HalfPlaneLine) :
    projectedCarrier S.model.halfPlaneCover L = projectedCarrier S.model.halfPlaneCover M ↔
      ¬ (projectedCarrier S.model.halfPlaneCover L ∩
        projectedCarrier S.model.halfPlaneCover M).Countable := by
  constructor
  · intro he
    rw [he, Set.inter_self]
    exact model_projectedCarrier_not_countable S.model M
  · intro h
    by_contra he
    exact h (model_projectedCarrier_inter_countable_of_ne S.model L M he)

end GeodesicRigidity

end LowDimensionalTopology.Geometry
