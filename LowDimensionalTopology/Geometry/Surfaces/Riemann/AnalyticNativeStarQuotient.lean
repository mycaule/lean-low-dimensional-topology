/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeHalfPlaneFiberGerms
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticStarQuotient
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.SigmaAtlas

/-! Analytic descent and native real SL transport on one and the SAME
covering open neighborhood of the actual gluing core. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Surfaces
open OAI.Yamabe.Manifolds OAI.Yamabe.Surgery

/-- Combining the two actual face transports before descent keeps the
chosen atlas and every native covering square on the same open domain. -/
theorem exists_analytic_native_star_quotient
    {I : Type} {X : I → Type} [∀ i, TopologicalSpace (X i)] [∀ i, Nonempty (X i)]
    (R : ∀ i, RiemannSurface (X i)) (M : ∀ i, HyperbolicSurfaceModel (R i))
    (G : StarGlue (Σ i, X i)) (p : (Σ i, X i) → G.M) (hp : G.QuotientConditions p)
    (hface : ∀ l, ∀ x ∈ G.d l, ∃ (s : Set (Σ i, X i)) (hs : IsOpen s), x ∈ s ∧
      RiemannAnalyticMap
        ((RiemannAtlas.sigma (fun i => (R i).toRiemannAtlas)).liftLocalHomeomorph
          (Subtype.val : s → Σ i, X i) hs.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
        (RiemannAtlas.sigma (fun i => (R i).toRiemannAtlas)) (fun z : s => G.f l z.val))
    (hnative : ∀ l, ∀ x ∈ G.d l, ∀ᶠ z in 𝓝 x, NativeHalfPlaneFiberGerm M p z (G.f l z)) :
    ∃ (V : Set (Σ i, X i)) (hV : IsOpen V), G.K ⊆ V ∧
      IsLocalHomeomorphOn p V ∧ p '' V = univ ∧
      (∀ x ∈ V, ∀ y ∈ V, p x = p y → NativeHalfPlaneFiberGerm M p x y) ∧
      ∃ B : RiemannAtlas G.M,
        RiemannAnalyticMap
          ((RiemannAtlas.sigma (fun i => (R i).toRiemannAtlas)).liftLocalHomeomorph
            (Subtype.val : V → Σ i, X i) hV.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
          B (fun z : V => p z.val) := by
  let (i : I) : T2Space (X i) := (R i).t2Space
  let A := RiemannAtlas.sigma (fun i => (R i).toRiemannAtlas)
  let P := fun x y => A.AnalyticFiberGerm p x y ∧ NativeHalfPlaneFiberGerm M p x y
  have htrans : ∀ ⦃x y z⦄, P x y → P y z → P x z := by
    intro x y z hxy hyz
    exact ⟨hxy.1.trans hyz.1, NativeHalfPlaneFiberGerm.trans M p hxy.2 hyz.2⟩
  have hrefl : ∀ x ∈ G.K, ∀ᶠ z in 𝓝 x, P z z := by
    intro x _hx
    exact Eventually.of_forall fun z =>
      ⟨RiemannAtlas.AnalyticFiberGerm.refl A p z, NativeHalfPlaneFiberGerm.refl M p z⟩
  have hedge : ∀ l, ∀ x ∈ G.d l, ∀ᶠ z in 𝓝 x, P z (G.f l z) := by
    intro l x hx
    obtain ⟨s, hs, hxs, ha⟩ := hface l x hx
    exact (analyticFiberGerms_eventually_of_open_analytic A p s hs (G.f l) ha hxs (hp.step hx)).and
      (hnative l x hx)
  obtain ⟨V, hV, hKV, hlh, hcover, ht⟩ :=
    exists_star_quotient_relation_neighborhood G p hp P htrans hrefl hedge
  have ha : ∀ x ∈ V, ∀ y ∈ V, p x = p y → A.AnalyticFiberGerm p x y :=
    fun x hx y hy he => (ht x hx y hy he).1
  refine ⟨V, hV, hKV, hlh, hcover, fun x hx y hy he => (ht x hx y hy he).2,
    A.descendOnOpen p V hV hlh hcover ha, ?_⟩
  exact A.descendOnOpen_projection_analytic p V hV hlh hcover ha

end LowDimensionalTopology.Geometry.Surfaces
