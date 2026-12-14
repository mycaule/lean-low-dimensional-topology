module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter07.SurfaceDescent
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homeomorph.Lemmas

public section

open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

open Surfaces

theorem homeomorph_and_surjective_of_halfPlane_lift {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (S : ClosedHyperbolicSurface X) (T : ClosedHyperbolicSurface Y)
    (f : X → Y) (hf : Function.Bijective f) (F : ℍ → ℍ) (hF : Continuous F)
    (hπ : ∀ z, T.model.halfPlaneCover (F z) = f (S.model.halfPlaneCover z)) :
    IsHomeomorph f ∧ Function.Surjective F := by
  let : CompactSpace X := S.compactSpace
  let : T2Space Y := T.t2Space
  have hq := S.model.halfPlaneCover_covering.isQuotientMap S.model.halfPlaneCover_surjective
  have hfc : Continuous f := hq.continuous_iff.mpr (by
    rw [show f ∘ S.model.halfPlaneCover = T.model.halfPlaneCover ∘ F from
      funext (fun z => (hπ z).symm)]
    exact T.model.halfPlaneCover_covering.continuous.comp hF)
  let e := Equiv.ofBijective f hf
  have he : Continuous e := hfc
  let H := he.homeoOfEquivCompactToT2
  have hcov (z : ℍ) : T.model.halfPlaneCover (F z) = H (S.model.halfPlaneCover z) := hπ z
  refine ⟨isHomeomorph_iff_continuous_bijective.mpr ⟨hfc, hf⟩, ?_⟩
  intro w
  let z₀ : ℍ := default
  let β := PathConnectedSpace.somePath (F z₀) w
  let γ : C(unitInterval, X) := ⟨fun t => H.symm (T.model.halfPlaneCover (β t)),
    H.symm.continuous.comp (T.model.halfPlaneCover_covering.continuous.comp β.continuous)⟩
  have hstart : γ 0 = S.model.halfPlaneCover z₀ := by
    change H.symm (T.model.halfPlaneCover (β 0)) = _
    rw [β.source, hcov, H.symm_apply_apply]
  let α := S.model.halfPlaneCover_covering.liftPath γ z₀ hstart
  have hα (t : unitInterval) : S.model.halfPlaneCover (α t) = γ t :=
    congrFun (S.model.halfPlaneCover_covering.liftPath_lifts γ z₀ hstart) t
  have hα₀ : α 0 = z₀ := S.model.halfPlaneCover_covering.liftPath_zero γ z₀ hstart
  have hlifts : T.model.halfPlaneCover ∘ (F ∘ α) = T.model.halfPlaneCover ∘ β := by
    funext t
    change T.model.halfPlaneCover (F (α t)) = T.model.halfPlaneCover (β t)
    rw [hcov, hα]
    exact H.apply_symm_apply _
  have hpath : F ∘ α = β := T.model.halfPlaneCover_covering.eq_of_comp_eq
    (hF.comp α.continuous) β.continuous hlifts 0 ((congrArg F hα₀).trans β.source.symm)
  exact ⟨α 1, (congrFun hpath 1).trans β.target⟩

end LowDimensionalTopology.Geometry.GeodesicRigidity
