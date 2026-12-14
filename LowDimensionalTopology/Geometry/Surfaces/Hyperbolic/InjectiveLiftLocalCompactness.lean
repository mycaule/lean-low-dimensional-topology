module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FiniteGeodesicLocalSectors
public import Mathlib.Topology.MetricSpace.ProperSpace

/-! Compact closure of an injectively projected chamber from actual finite local sectors. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- Finite bounded native local sectors and injectivity of the original
cover on one chamber force that chamber's actual native closure to be compact.
Deck moves align each connected sector; injectivity keeps just one branch. -/
theorem HyperbolicSurfaceModel.isCompact_closure_lift_component_of_local_sectors
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) (Z : Set X)
    (hlocal : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∃ F : Finset (Set ℍ),
      (∀ S ∈ F, IsPreconnected S ∧ Bornology.IsBounded S ∧ S ⊆ M.halfPlaneCover ⁻¹' Zᶜ) ∧
      (⋃ S ∈ F, M.halfPlaneCover '' S) = W \ Z)
    (z : M.halfPlaneCover ⁻¹' Zᶜ)
    (hinj : InjOn M.halfPlaneCover (connectedComponentIn (M.halfPlaneCover ⁻¹' Zᶜ) z.val)) :
    IsCompact (closure (connectedComponentIn (M.halfPlaneCover ⁻¹' Zᶜ) z.val)) := by
  classical
  let := R.compactSpace
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  let U := connectedComponentIn (M.halfPlaneCover ⁻¹' Zᶜ) z.val
  choose W hW hxW F hF hcover using hlocal
  have hpiece (x : X) (S : F x) : ∃ K : Set ℍ, IsCompact K ∧
      ∀ w ∈ U, M.halfPlaneCover w ∈ M.halfPlaneCover '' S.val → w ∈ K := by
    by_cases hbranch : ∃ v ∈ S.val, ∃ w ∈ U, M.halfPlaneCover v = M.halfPlaneCover w
    · obtain ⟨v, hv, w, hw, hvw⟩ := hbranch
      obtain ⟨g, hg, hgv⟩ := (hp.2.2.2 v w).mp hvw
      have hdeck := (hΓ g).mp hg
      let G := (hSLIsometry g).toHomeomorph
      have hGScomp : G '' S.val ⊆ M.halfPlaneCover ⁻¹' Zᶜ := by
        rintro _ ⟨a, ha, rfl⟩
        change M.halfPlaneCover (g • a) ∈ Zᶜ
        rw [hdeck]
        exact (hF x S.val S.property).2.2 ha
      have hGS : G '' S.val ⊆ U := by
        have hsub := ((hF x S.val S.property).1.image G G.continuous.continuousOn).subset_connectedComponentIn
          (mem_image_of_mem G hv) hGScomp
        have hgw : G v = w := hgv
        rw [hgw, ← connectedComponentIn_eq hw] at hsub
        exact hsub
      let K := G '' closure S.val
      refine ⟨K, ((hF x S.val S.property).2.1.isCompact_closure).image G.continuous, ?_⟩
      intro a ha hpa
      obtain ⟨b, hb, hpba⟩ := hpa
      have he : G b = a := hinj (hGS (mem_image_of_mem G hb)) ha
        ((hdeck b).trans hpba)
      exact ⟨b, subset_closure hb, he⟩
    · refine ⟨∅, isCompact_empty, ?_⟩
      intro w hw hpw
      obtain ⟨v, hv, hvw⟩ := hpw
      exact (hbranch ⟨v, hv, w, hw, hvw⟩).elim
  choose K hK hKcover using hpiece
  have hcoverX : (univ : Set X) ⊆ ⋃ x : X, W x :=
    fun x _ => mem_iUnion.mpr ⟨x, hxW x⟩
  obtain ⟨J, hJ⟩ := (isCompact_univ : IsCompact (univ : Set X)).elim_finite_subcover W hW hcoverX
  let C := ⋃ x ∈ J, ⋃ S : F x, K x S
  have hC : IsCompact C := J.isCompact_biUnion (fun x _ => isCompact_iUnion (hK x))
  have hUC : U ⊆ C := by
    intro w hw
    obtain ⟨x, hxJ, hwW⟩ := mem_iUnion₂.mp (hJ (mem_univ (M.halfPlaneCover w)))
    have hwZ : M.halfPlaneCover w ∉ Z :=
      connectedComponentIn_subset (M.halfPlaneCover ⁻¹' Zᶜ) z.val hw
    have hwp : M.halfPlaneCover w ∈ ⋃ S ∈ F x, M.halfPlaneCover '' S :=
      (hcover x).symm ▸ (show M.halfPlaneCover w ∈ W x \ Z from ⟨hwW, hwZ⟩)
    obtain ⟨S, hS, hwpS⟩ := mem_iUnion₂.mp hwp
    exact mem_iUnion₂.mpr ⟨x, hxJ, mem_iUnion.mpr ⟨⟨S, hS⟩, hKcover x ⟨S, hS⟩ w hw hwpS⟩⟩
  exact hC.of_isClosed_subset isClosed_closure (closure_minimal hUC hC.isClosed)

end LowDimensionalTopology.Geometry.Surfaces
