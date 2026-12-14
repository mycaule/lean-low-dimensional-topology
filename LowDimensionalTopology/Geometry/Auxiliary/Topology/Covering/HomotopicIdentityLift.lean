/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Algebra.MulAction

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped unitInterval
namespace LowDimensionalTopology.Geometry.Auxiliary.Topology

/-- A genuine homotopy from the identity gives a lift commuting with every
actual deck action. Regular fibers then make this lift a homeomorphism. -/
theorem exists_equivariant_homeomorph_lift_homotopy_of_homotopic_id
    {G E X : Type*} [Group G] [TopologicalSpace E] [TopologicalSpace X]
    [PreconnectedSpace E] [MulAction G E] [ContinuousConstSMul G E]
    (p : E → X) (hp : IsCoveringMap p) (hsurj : Function.Surjective p)
    (hdeck : ∀ (g : G) x, p (g • x) = p x)
    (hfiber : ∀ u v, p u = p v ↔ ∃ g : G, g • u = v)
    (h : X ≃ₜ X)
    (hhom : ContinuousMap.Homotopic (ContinuousMap.ofClass h) (ContinuousMap.id X)) :
    ∃ F : E ≃ₜ E, ∃ T : ContinuousMap.Homotopy (ContinuousMap.id E) (ContinuousMap.ofClass F),
      (∀ x, p (F x) = h (p x)) ∧
      ∀ (t : I) (g : G) x, T (t, g • x) = g • T (t, x) := by
  obtain ⟨H⟩ := hhom.symm
  let K : C(I × E, X) := H.toContinuousMap.comp
    ⟨fun z => (z.1, p z.2), continuous_fst.prodMk (hp.continuous.comp continuous_snd)⟩
  have hzero (x : E) : K (0, x) = p ((ContinuousMap.id E) x) := H.apply_zero (p x)
  let L := hp.liftHomotopy K (ContinuousMap.id E) hzero
  have hL (t : I) (x : E) : p (L (t, x)) = H (t, p x) :=
    congrFun (hp.liftHomotopy_lifts K (ContinuousMap.id E) hzero) (t, x)
  have hLzero (x : E) : L (0, x) = x := hp.liftHomotopy_zero K (ContinuousMap.id E) hzero x
  let f : C(E, E) := L.comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩
  have hf (x : E) : p (f x) = h (p x) := (hL 1 x).trans (H.apply_one (p x))
  have hequiv_all (g : G) (x : E) (t : I) : L (t, g • x) = g • L (t, x) := by
    have h₁ : Continuous (fun t : I => L (t, g • x)) :=
      L.continuous.comp (continuous_id.prodMk continuous_const)
    have h₂ : Continuous (fun t : I => g • L (t, x)) :=
      (Homeomorph.smul g).continuous.comp
        (L.continuous.comp (continuous_id.prodMk continuous_const))
    have hsquare : p ∘ (fun t : I => L (t, g • x)) =
        p ∘ (fun t : I => g • L (t, x)) := by
      funext t
      change p (L (t, g • x)) = p (g • L (t, x))
      rw [hdeck, hL, hL, hdeck]
    have heq := hp.eq_of_comp_eq h₁ h₂ hsquare 0 (by rw [hLzero, hLzero])
    exact congrFun heq t
  have hequiv (g : G) (x : E) : f (g • x) = g • f x := hequiv_all g x 1
  have hinj : Function.Injective f := by
    intro u v huv
    have hpv : p u = p v := h.injective (by rw [← hf, ← hf, huv])
    obtain ⟨g, hg⟩ := (hfiber u v).mp hpv
    have hfixed : g • f u = f u := (hequiv g u).symm.trans ((congrArg f hg).trans huv.symm)
    have heq : (fun x : E => g • x) = id := hp.eq_of_comp_eq
      (Homeomorph.smul g).continuous continuous_id (by funext x; exact hdeck g x)
      (f u) hfixed
    exact (congrFun heq u).symm.trans hg
  have hsurjf : Function.Surjective f := by
    intro v
    obtain ⟨u, hu⟩ := hsurj (h.symm (p v))
    have hpu : p (f u) = p v := by rw [hf, hu, h.apply_symm_apply]
    obtain ⟨g, hg⟩ := (hfiber (f u) v).mp hpu
    exact ⟨g • u, (hequiv g u).trans hg⟩
  have hlocal : IsLocalHomeomorph f := by
    apply IsLocalHomeomorph.of_comp (g := p) _ hp.isLocalHomeomorph f.continuous
    have heq : p ∘ f = h ∘ p := funext hf
    rw [heq]
    exact h.isLocalHomeomorph.comp hp.isLocalHomeomorph
  let F : E ≃ₜ E := hlocal.toHomeomorphOfBijective ⟨hinj, hsurjf⟩
  let T : ContinuousMap.Homotopy (ContinuousMap.id E) (ContinuousMap.ofClass F) :=
    { toContinuousMap := L
      map_zero_left := hLzero
      map_one_left := fun _ => rfl }
  exact ⟨F, T, hf, fun t g x => hequiv_all g x t⟩

/-- The same actual lift with its endpoint equivariance; the whole equivariant
homotopy is supplied by the stronger producer. -/
theorem exists_equivariant_homeomorph_lift_of_homotopic_id
    {G E X : Type*} [Group G] [TopologicalSpace E] [TopologicalSpace X]
    [PreconnectedSpace E] [MulAction G E] [ContinuousConstSMul G E]
    (p : E → X) (hp : IsCoveringMap p) (hsurj : Function.Surjective p)
    (hdeck : ∀ (g : G) x, p (g • x) = p x)
    (hfiber : ∀ u v, p u = p v ↔ ∃ g : G, g • u = v)
    (h : X ≃ₜ X)
    (hhom : ContinuousMap.Homotopic (ContinuousMap.ofClass h) (ContinuousMap.id X)) :
    ∃ F : E ≃ₜ E, (∀ x, p (F x) = h (p x)) ∧
      ∀ (g : G) x, F (g • x) = g • F x := by
  obtain ⟨F, T, hF, hT⟩ := exists_equivariant_homeomorph_lift_homotopy_of_homotopic_id
    p hp hsurj hdeck hfiber h hhom
  refine ⟨F, hF, ?_⟩
  intro g x
  simpa only [T.apply_one, ContinuousMap.coe_ofClass] using hT 1 g x

end LowDimensionalTopology.Geometry.Auxiliary.Topology
