module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CyclicQuotientProjection
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.SeparatedMap

/-!
# The original cyclic projection is a covering

On a connected evenly covered neighborhood of the original surface, descend
the disc-cover sections to the cyclic quotient. Local injectivity and the
Hausdorff topology identify exactly those sections with the same fiber point.
The resulting disjoint sections give the required actual covering chart.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic

/-- The projection from the entire original cyclic quotient to the original
surface is an actual covering map. -/
theorem HyperbolicSurfaceModel.cyclicQuotientProjection_covering
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (f : M.group) :
    IsCoveringMap (M.cyclicQuotientProjection f) := by
  classical
  let N := M.cyclicQuotientModel f
  let C := MobiusDomainQuotient (M.cyclicQuotientDomain f)
  let F := M.cyclicQuotientProjection f
  let p := M.discCover
  let q := N.discCover
  let := (M.cyclicQuotientSurface f).t2Space
  let := R.toRiemannAtlas.locallyPathConnectedSpace
  have hF : IsLocalHomeomorph F := M.cyclicQuotientProjection_isLocalHomeomorph f
  have hsep : IsSeparatedMap F := T2Space.isSeparatedMap F
  intro x
  let J := F ⁻¹' {x}
  have hJ : DiscreteTopology J := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro j
    obtain ⟨l, hjl, hl⟩ := hF j.val
    have hsingle : ({j} : Set J) = Subtype.val ⁻¹' l.source := by
      ext k
      constructor
      · rintro rfl
        exact hjl
      · intro hk
        apply mem_singleton_iff.mpr
        apply Subtype.ext
        apply l.injOn hk hjl
        rw [← hl]
        exact k.property.trans j.property.symm
    rw [hsingle]
    exact l.open_source.preimage continuous_subtype_val
  let : DiscreteTopology J := hJ
  obtain ⟨_hI, U₀, hx₀, hU₀, _hpU₀, H, hH⟩ := M.discCover_covering x
  obtain ⟨U, hUU₀, hU, hxU, hUc⟩ :=
    (locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
      (inferInstance : LocallyConnectedSpace X)) x U₀ (hU₀.mem_nhds hx₀)
  let : PreconnectedSpace U := Subtype.preconnectedSpace hUc.isPreconnected
  let xU : U := ⟨x, hxU⟩
  let I₀ := p ⁻¹' {x}
  let s : I₀ → C(U, extendedUnitDisc) := fun i =>
    ⟨fun u => (H.symm (⟨u.val, hUU₀ u.property⟩, i)).val, by fun_prop⟩
  have hs (i : I₀) (u : U) : p (s i u) = u.val := by
    exact (hH (H.symm (⟨u.val, hUU₀ u.property⟩, i))).symm.trans
      (congrArg (fun v : U₀ × (M.discCover ⁻¹' {x}) => v.1.val)
        (H.apply_symm_apply (⟨u.val, hUU₀ u.property⟩, i)))
  have hreturn (z : extendedUnitDisc) (hz : p z ∈ U) :
      s (H ⟨z, hUU₀ hz⟩).2 ⟨p z, hz⟩ = z := by
    have hpair : (⟨p z, hUU₀ hz⟩, (H ⟨z, hUU₀ hz⟩).2) =
        H ⟨z, hUU₀ hz⟩ := by
      apply Prod.ext
      · apply Subtype.ext
        change p z = (H ⟨z, hUU₀ hz⟩).1.val
        exact (hH ⟨z, hUU₀ hz⟩).symm
      · rfl
    change (H.symm (⟨p z, hUU₀ hz⟩, (H ⟨z, hUU₀ hz⟩).2)).val = z
    rw [hpair, H.symm_apply_apply]
  let z₀ : J → extendedUnitDisc := fun j => Function.surjInv N.discCover_surjective j.val
  have hz₀ (j : J) : q (z₀ j) = j.val := Function.surjInv_eq N.discCover_surjective _
  have hpz₀ (j : J) : p (z₀ j) = x := by
    change F (q (z₀ j)) = x
    rw [hz₀]
    exact j.property
  have hzU (j : J) : p (z₀ j) ∈ U := by rw [hpz₀]; exact hxU
  let i₀ : J → I₀ := fun j => (H ⟨z₀ j, hUU₀ (hzU j)⟩).2
  let β : J → C(U, C) := fun j =>
    ⟨fun u => q (s (i₀ j) u), N.discCover_covering.continuous.comp (s (i₀ j)).continuous⟩
  have hβ (j : J) (u : U) : F (β j u) = u.val := hs (i₀ j) u
  have hβ₀ (j : J) : β j xU = j.val := by
    have hret := hreturn (z₀ j) (hzU j)
    have harg : (⟨p (z₀ j), hzU j⟩ : U) = xU := Subtype.ext (hpz₀ j)
    rw [harg] at hret
    exact (congrArg q hret).trans (hz₀ j)
  have hunique (b c : C(U, C))
      (hb : ∀ u : U, F (b u) = u.val) (hc : ∀ u : U, F (c u) = u.val)
      (u : U) (hu : b u = c u) : b = c := by
    apply ContinuousMap.ext
    intro v
    exact congrFun (hsep.eq_of_comp_eq hF.isLocallyInjective b.continuous c.continuous
      (funext fun t => (hb t).trans (hc t).symm) u hu) v
  let T : U × J → F ⁻¹' U := fun uj =>
    ⟨β uj.2 uj.1, by
      change F (β uj.2 uj.1) ∈ U
      rw [hβ]
      exact uj.1.property⟩
  have hT : Function.Bijective T := by
    constructor
    · rintro ⟨u, j⟩ ⟨v, k⟩ he
      have huv : u = v := by
        apply Subtype.ext
        simpa only [T, hβ] using congrArg (fun y : F ⁻¹' U => F y.val) he
      cases huv
      refine Prod.ext (by rfl) ?_
      apply Subtype.ext
      have hfun := hunique (β j) (β k) (hβ j) (hβ k) u (congrArg Subtype.val he)
      simpa only [hβ₀] using congrArg (fun b : C(U, C) => b xU) hfun
    · intro y
      obtain ⟨z, hz⟩ := N.discCover_surjective y.val
      change q z = y.val at hz
      have hpz : p z ∈ U := by
        change F (q z) ∈ U
        rw [hz]
        exact y.property
      let i : I₀ := (H ⟨z, hUU₀ hpz⟩).2
      let γ : C(U, C) :=
        ⟨fun u => q (s i u), N.discCover_covering.continuous.comp (s i).continuous⟩
      have hγ (u : U) : F (γ u) = u.val := hs i u
      let j : J := ⟨γ xU, hγ xU⟩
      have hfun : β j = γ := hunique (β j) γ (hβ j) hγ xU (hβ₀ j)
      refine ⟨(⟨p z, hpz⟩, j), Subtype.ext ?_⟩
      change β j ⟨p z, hpz⟩ = y.val
      calc
        β j ⟨p z, hpz⟩ = γ ⟨p z, hpz⟩ := congrArg (fun b : C(U, C) => b ⟨p z, hpz⟩) hfun
        _ = q z := congrArg q (hreturn z hpz)
        _ = y.val := hz
  have hTc : Continuous T := by
    apply continuous_prod_of_discrete_right.mpr
    intro j
    exact (β j).continuous.subtype_mk _
  have hTo : IsOpenMap T := by
    apply isOpenMap_prod_of_discrete_right.mpr
    intro j
    have he : F ∘ β j = (Subtype.val : U → X) := funext (hβ j)
    have hβe : IsOpenEmbedding (β j) := hF.isOpenEmbedding_of_comp
      (by rw [he]; exact hU.isOpenEmbedding_subtypeVal) (β j).continuous
    exact hβe.isOpenMap.subtype_mk _
  let E : U × J ≃ₜ F ⁻¹' U :=
    (Equiv.ofBijective T hT).toHomeomorphOfContinuousOpen hTc hTo
  refine ⟨hJ, U, hxU, hU, hU.preimage F.continuous, E.symm, ?_⟩
  intro y
  calc
    (E.symm y).1.val = F (T (E.symm y)).val := (hβ _ _).symm
    _ = F y.val := congrArg (fun v : F ⁻¹' U => F v.val) (E.apply_symm_apply y)

end LowDimensionalTopology.Geometry.Surfaces
