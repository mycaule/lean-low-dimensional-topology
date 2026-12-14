/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FixedSourceWordMonodromy
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalWordDeck
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsHomotopicComponent
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsHomeomorphicTargetTransport

/-!
# Fixed original words intertwine the actual marked covering lifts

A genuine source deck matrix is represented by one source loop based at
the fixed polygon vertex.  Its same fixed word then intertwines every
actual lift of every smooth marking that has the canonical lift base.
The lift is used only as a homeomorphism here.  Its endpoint monodromy,
not a replacement free-class word, proves the simultaneous action identity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation Hyperbolic

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g}

/-- The exact source deck matrix has one fixed canonical word whose
actual action intertwines every based lift of the original smooth marking.
All words for a source peripheral system can use the SAME source lift base
and the SAME target covering lift. -/
theorem exists_fixed_original_word_intertwining_marking_lifts
    (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hdeck : ∀ u, M.halfPlaneCover (A • u) = M.halfPlaneCover u)
    (z₀ : ℍ) (hz₀ : M.halfPlaneCover z₀ = e.symm (boundaryBase g).val) :
    ∃ w : FreeGroup (StandardLabels g),
      ∀ (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m)
        (F : ℍ ≃ₜ ℍ),
        (∀ u, P.model.halfPlaneCover (F u) = m.markingMap (M.halfPlaneCover u)) →
        F z₀ = P.liftBase →
        ∀ u, F (A • u) =
          (FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) w) • F u := by
  let δ : Path z₀ (A • z₀) := PathConnectedSpace.somePath z₀ (A • z₀)
  let β : Path (e.symm (boundaryBase g).val) (e.symm (boundaryBase g).val) :=
    (δ.map M.halfPlaneCover_covering.continuous).cast hz₀.symm ((hdeck z₀).trans hz₀).symm
  obtain ⟨w, hw⟩ := fixedSourceWord_actual_monodromy (R := R) (hg := hg) (e := e) (pathClass β)
  refine ⟨w, ?_⟩
  intro m P F hF hF₀
  let βm := β.map m.markingMap.continuous
  let Γ : C(I, ℍ) := (ContinuousMap.ofClass F).comp δ.toContinuousMap
  have hΓ (t : I) : P.model.halfPlaneCover (Γ t) = βm t := by
    exact hF (δ t)
  have hΓ₀ : Γ 0 = P.liftBase := by
    change F (δ 0) = P.liftBase
    rw [δ.source, hF₀]
  have hΓ₁ : Γ 1 = F (A • z₀) := congrArg F δ.target
  let q := covering_deck_isQuotientCoveringMap P.model.halfPlaneCover_covering
    P.model.halfPlaneCover_surjective
  let C := P.model.markedPolygonCoverEquiv (m.marking.toHomeomorph.symm.trans e)
    P.liftBase P.liftBase_proj
  have hmon : (C (pathClass βm)).unop • P.liftBase = Γ 1 := by
    change (q.fundamentalGroupToMulOpposite ⟨P.liftBase, P.liftBase_proj⟩
      (pathClass βm)).unop • P.liftBase = Γ 1
    rw [q.unop_fundamentalGroupToMulOpposite_smul]
    exact q.isCoveringMap.monodromy_eq_apply_one (funext hΓ) hΓ₀
  have hmap : FundamentalGroup.map m.markingMap (e.symm (boundaryBase g).val)
      (pathClass β) = pathClass βm := by
    rw [pathClass_eq_fromPath, TauCeti.FundamentalGroup.map_fromPath, pathClass_eq_fromPath]
  let S := FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) w
  have hend : F (A • z₀) = S • F z₀ := by
    have hword := hw m P P.liftBase
    rw [hmap] at hword
    change S • P.liftBase = (C (pathClass βm)).unop • P.liftBase at hword
    rw [hF₀]
    exact hΓ₁.symm.trans (hmon.symm.trans hword.symm)
  have hwhole : (fun u : ℍ => F (A • u)) = (fun u : ℍ => S • F u) := by
    apply P.model.halfPlaneCover_covering.eq_of_comp_eq
      (F.continuous.comp (continuous_const_smul A))
      ((continuous_const_smul S).comp F.continuous) ?_ z₀ hend
    funext u
    change P.model.halfPlaneCover (F (A • u)) = P.model.halfPlaneCover (S • F u)
    rw [hF, hdeck, canonicalWord_preserves_halfPlaneCover, hF]
  exact congrFun hwhole

end LowDimensionalTopology.Geometry.Teichmuller
