module
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.Covering.LocalHomeomorphPathContinuation

/-!
# Global inverse from actual lifts of a based contraction

The parameter lifting neighbourhood theorem proves continuity of the chosen
endpoint section. Separation and local injectivity then identify its composite
with the identity on the original connected source.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Auxiliary.Topology

/-- Genuine lifts of one continuous based contraction give a global inverse.
Continuity of the inverse is proved by the local-homeomorphism parameter lifting
neighbourhood theorem and uniqueness of actual lifts with the same initial point. -/
theorem homeomorph_of_based_contraction_lifts
    {C H : Type*} [TopologicalSpace C] [TopologicalSpace H] [T2Space C] [ConnectedSpace C]
    (d : C → H) (hd : IsLocalHomeomorph d) (c₀ : C) (R : C(I × H, H))
    (h₁ : ∀ x, R (1, x) = x)
    (hbase : ∀ t, R (t, d c₀) = d c₀)
    (hlift : ∀ x, ∃ Γ : C(I, C), d ∘ Γ = (fun t => R (t, x)) ∧ Γ 0 = c₀) :
    ∃ E : C ≃ₜ H, (E : C → H) = d := by
  choose Γ hΓ hΓ₀ using hlift
  let g : I × H → C := fun p => Γ p.2 p.1
  have hg : d ∘ g = R := by
    funext p
    exact congrFun (hΓ p.2) p.1
  have hg₀ : Continuous (fun x => g (0, x)) :=
    continuous_const.congr (fun x => (hΓ₀ x).symm)
  let F : H → C := fun x => Γ x 1
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨N, hN, g', hg'cont, hg'lift, hg'₀, -⟩ :=
      hd.exists_lift_nhds hg hg₀ x (Γ x).continuous
    have heq (y : H) (hy : y ∈ N) : (fun t : I => g' (t, y)) = Γ y := by
      apply (T2Space.isSeparatedMap d).eq_of_comp_eq hd.isLocallyInjective
      · exact hg'cont.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _, hy⟩)
      · exact (Γ y).continuous
      · funext t
        exact (congrFun hg'lift (t, y)).trans (congrFun (hΓ y) t).symm
      · exact (show g' (0, y) = Γ y 0 from hg'₀ y)
    have hprod : (univ ×ˢ N : Set (I × H)) ∈ 𝓝 (1, x) := prod_mem_nhds univ_mem hN
    have hc := (hg'cont.continuousAt hprod).comp (continuous_const.prodMk continuous_id).continuousAt
    apply hc.congr_of_eventuallyEq
    filter_upwards [hN] with y hy
    exact (congrFun (heq y hy) 1).symm
  have hsection (x : H) : d (F x) = x := (congrFun (hΓ x) 1).trans (h₁ x)
  have hanchor : F (d c₀) = c₀ := by
    have heq : (Γ (d c₀) : I → C) = fun _ => c₀ := by
      apply (T2Space.isSeparatedMap d).eq_of_comp_eq hd.isLocallyInjective
        (Γ (d c₀)).continuous continuous_const
      · funext t
        exact (congrFun (hΓ (d c₀)) t).trans (hbase t)
      · exact hΓ₀ _
    exact congrFun heq 1
  have hleft : F ∘ d = id := by
    apply (T2Space.isSeparatedMap d).eq_of_comp_eq hd.isLocallyInjective
      (hF.comp hd.continuous) continuous_id
    · funext z
      exact hsection (d z)
    · exact hanchor
  have hbij : Function.Bijective d := by
    refine ⟨?_, fun x => ⟨F x, hsection x⟩⟩
    intro x y hxy
    exact (congrFun hleft x).symm.trans ((congrArg F hxy).trans (congrFun hleft y))
  exact ⟨hd.toHomeomorphOfBijective hbij, rfl⟩

end LowDimensionalTopology.Geometry.Auxiliary.Topology
