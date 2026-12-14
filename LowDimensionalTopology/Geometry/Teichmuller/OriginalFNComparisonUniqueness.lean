/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCuffBoundaryCompatibility
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticAccumulationIdentity

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces

private theorem original_simple_cuff_infinite
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X)) :
    (range q.curve).Infinite := by
  have h := Set.infinite_range_of_injective hq
  have hr : range (q.periodic.lift : AddCircle (1 : ℝ) → X) = range q.curve := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      induction z using QuotientAddGroup.induction_on with
      | H t => exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨(t : AddCircle (1 : ℝ)), q.periodic.lift_coe t⟩
  exact hr ▸ h

/-- Whole analytic comparisons of the same original labelled pants are
unique. The actual common book-left convention determines orientation;
the selected shortest foot and ordered phases fix every cuff point, and
analytic continuation fixes the entire original extension. -/
theorem OriginalFNRealization.analytic_comparisons_unique_of_common_left
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {S : ClosedRiemannSurface Y}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {N : HyperbolicSurfaceModel S.toRiemannSurface}
    {g : ℕ} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (F H : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hF : ∀ a, RiemannAnalyticMap (D.pants a).riemannSurface.toRiemannAtlas
      (E.pants a).riemannSurface.toRiemannAtlas (F a))
    (hH : ∀ a, RiemannAnalyticMap (D.pants a).riemannSurface.toRiemannAtlas
      (E.pants a).riemannSurface.toRiemannAtlas (H a))
    (hKF : ∀ a, F a '' (D.pants a).kernel = (E.pants a).kernel)
    (hKH : ∀ a, H a '' (D.pants a).kernel = (E.pants a).kernel)
    (hLF : ∀ a i, F a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve)
    (hLH : ∀ a i, H a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve)
    (left : Fin (3 * g - 3) → Fin 2)
    (hleftD : ∀ j, OriginalFNCopyLeftGerm D j (left j))
    (hleftE : ∀ j, OriginalFNCopyLeftGerm E j (left j)) : F = H := by
  have hcopy (s : Fin (3 * g - 3) × Fin 2) :
      (D.copyCuffTraceComparison E F hLF s : range (D.cuff s.1).curve → range (E.cuff s.1).curve) =
      (D.copyCuffTraceComparison E H hLH s : range (D.cuff s.1).curve → range (E.cuff s.1).curve) := by
    exact originalCuff_maps_eq_of_ordered_phase (D.cuff s.1) (E.cuff s.1)
      (D.simple s.1) (E.simple s.1)
      (D.copyCuffTraceComparison E F hLF s) (D.copyCuffTraceComparison E H hLH s)
      (D.copyCuffTraceComparison_preserves_phase E F hF hKF hLF s.1 s.2
        (left s.1) (hleftD s.1) (hleftE s.1))
      (D.copyCuffTraceComparison_preserves_phase E H hH hKH hLH s.1 s.2
        (left s.1) (hleftD s.1) (hleftE s.1))
      (D.foot s) (D.foot s) (E.foot s) (E.foot s)
      (D.copyCuffTraceComparison_foot E F hF hKF hLF s)
      (D.copyCuffTraceComparison_foot E H hH hKH hLH s)
      (by rw [originalCuffTwistPhase_self, originalCuffTwistPhase_self])
  have hindex (s : Fin (3 * g - 3) × Fin 2) : F (inc.copy s).1 = H (inc.copy s).1 := by
    let a := (inc.copy s).1
    let i := (inc.copy s).2
    let := (D.pants a).riemannSurface.connectedSpace
    let := (E.pants a).riemannSurface.t2Space
    have hOn : EqOn (F a) (H a) (range ((D.pants a).cuff i).curve) := by
      intro x hx
      have hz : (D.pants a).projection x ∈ range (D.cuff s.1).curve := by
        have h := ((D.pants a).projection_cuff_image i).le (mem_image_of_mem (D.pants a).projection hx)
        simpa only [a, i, Prod.eta, Equiv.symm_apply_apply] using h
      let z : range (D.cuff s.1).curve := ⟨(D.pants a).projection x, hz⟩
      have hfx := D.copyCuffTraceComparison_apply_projection E F hLF s ⟨x, hx⟩ z rfl
      have hhx := D.copyCuffTraceComparison_apply_projection E H hLH s ⟨x, hx⟩ z rfl
      apply (E.pants a).projection_injOn_cuff i
        ((hLF a i).le (mem_image_of_mem (F a) hx))
        ((hLH a i).le (mem_image_of_mem (H a) hx))
      exact hfx.symm.trans ((congrArg Subtype.val (congrFun (hcopy s) z)).trans hhx)
    have heq := (hF a).eq_of_eqOn_infinite_compact (hH a)
      ((D.pants a).cuff i).isCompact_trace
      (original_simple_cuff_infinite ((D.pants a).cuff i) ((D.pants a).simple i)) hOn
    exact Homeomorph.ext (congrFun heq)
  funext a
  have h := hindex (inc.copy.symm (a, 0))
  have ha : (inc.copy (inc.copy.symm (a, 0))).1 = a :=
    congrArg Prod.fst (inc.copy.apply_symm_apply (a, 0))
  exact Eq.mp (congrArg (fun z => F z = H z) ha) h

/-- A separately constructed comparison on one specified pants must be
the corresponding member of the already chosen whole family. -/
theorem OriginalFNRealization.analytic_comparison_unique_of_common_left
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {S : ClosedRiemannSurface Y}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {N : HyperbolicSurfaceModel S.toRiemannSurface}
    {g : ℕ} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (a : Fin (2 * g - 2)) (H : (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hF : ∀ a, RiemannAnalyticMap (D.pants a).riemannSurface.toRiemannAtlas
      (E.pants a).riemannSurface.toRiemannAtlas (F a))
    (hH : RiemannAnalyticMap (D.pants a).riemannSurface.toRiemannAtlas
      (E.pants a).riemannSurface.toRiemannAtlas H)
    (hKF : ∀ a, F a '' (D.pants a).kernel = (E.pants a).kernel)
    (hKH : H '' (D.pants a).kernel = (E.pants a).kernel)
    (hLF : ∀ a i, F a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve)
    (hLH : ∀ i, H '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve)
    (left : Fin (3 * g - 3) → Fin 2)
    (hleftD : ∀ j, OriginalFNCopyLeftGerm D j (left j))
    (hleftE : ∀ j, OriginalFNCopyLeftGerm E j (left j)) : F a = H := by
  classical
  let J := Function.update F a H
  have hJa (b : Fin (2 * g - 2)) :
      RiemannAnalyticMap (D.pants b).riemannSurface.toRiemannAtlas
        (E.pants b).riemannSurface.toRiemannAtlas (J b) := by
    by_cases hb : b = a
    · subst b
      simpa only [J, Function.update_self] using hH
    · simpa only [J, Function.update_of_ne hb] using hF b
  have hJK (b : Fin (2 * g - 2)) : J b '' (D.pants b).kernel = (E.pants b).kernel := by
    by_cases hb : b = a
    · subst b
      simpa only [J, Function.update_self] using hKH
    · simpa only [J, Function.update_of_ne hb] using hKF b
  have hJL (b : Fin (2 * g - 2)) (i : Fin 3) :
      J b '' range ((D.pants b).cuff i).curve = range ((E.pants b).cuff i).curve := by
    by_cases hb : b = a
    · subst b
      simpa only [J, Function.update_self] using hLH i
    · simpa only [J, Function.update_of_ne hb] using hLF b i
  have heq := D.analytic_comparisons_unique_of_common_left E F J hF hJa hKF hJK hLF hJL
    left hleftD hleftE
  simpa only [J, Function.update_self] using congrFun heq a

end LowDimensionalTopology.Geometry.Teichmuller
