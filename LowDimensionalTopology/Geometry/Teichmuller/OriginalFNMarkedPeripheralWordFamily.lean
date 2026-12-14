/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedWordIntertwining
public import LowDimensionalTopology.Geometry.Auxiliary.Topology.Covering.HomotopicIdentityLift

/-!
# A simultaneous fixed source-word family for marked pants transport

Every prescribed source deck system has one source word per element that
intertwines a SINGLE covering lift of every marking-compatible actual
homeomorphism.  An equivariant lift of its homotopy relative to the smooth
marking removes the basepoint conjugation simultaneously.  Thus the words
of a coherent source peripheral pair stay coherent on every target.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}

/-- The original half-plane cover has an equivariant homeomorphic lift
of every actual homeomorphism homotopic to identity.  Equivariance is with
the complete genuine deck group of the SAME cover. -/
theorem HyperbolicSurfaceModel.exists_equivariant_halfPlane_lift_of_homotopic_id
    (M : HyperbolicSurfaceModel R.toRiemannSurface) (h : X ≃ₜ X)
    (hhom : ContinuousMap.Homotopic (ContinuousMap.ofClass h) (ContinuousMap.id X)) :
    ∃ H : ℍ ≃ₜ ℍ,
      (∀ u, M.halfPlaneCover (H u) = h (M.halfPlaneCover u)) ∧
      ∀ (A : Matrix.SpecialLinearGroup (Fin 2) ℝ),
        (∀ u, M.halfPlaneCover (A • u) = M.halfPlaneCover u) →
        ∀ u, H (A • u) = A • H u := by
  let : SimplyConnectedSpace ℍ := hyperbolicPlane_simplyConnectedSpace
  let : LocallyPathConnectedSpace ℍ := (RiemannAtlas.ofManifold ℍ).locallyPathConnectedSpace
  have hfib (u v : ℍ) : M.halfPlaneCover u = M.halfPlaneCover v ↔
      ∃ a : deck M.halfPlaneCover, a • u = v := by
    constructor
    · exact covering_exists_deck_map M.halfPlaneCover_covering u v
    · rintro ⟨a, rfl⟩
      exact (deck.proj_smul a u).symm
  obtain ⟨H, hH, hcomm⟩ :=
    Auxiliary.Topology.exists_equivariant_homeomorph_lift_of_homotopic_id
      M.halfPlaneCover M.halfPlaneCover_covering M.halfPlaneCover_surjective
      (fun a u => deck.proj_smul a u) hfib h hhom
  refine ⟨H, hH, ?_⟩
  intro A hA u
  let a : deck M.halfPlaneCover := ⟨(hSLIsometry A).toHomeomorph, funext hA⟩
  exact hcomm a u

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation Hyperbolic

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g}

/-- A source deck system, and in particular a source pants peripheral
pair, has FIXED canonical words on the entire marked family.  For every
actual homeomorphism in the prescribed smooth marking class, ONE actual
covering homeomorphism intertwines all these words simultaneously. -/
theorem exists_fixed_original_peripheral_word_family
    {ι : Type*} (M : HyperbolicSurfaceModel R.toRiemannSurface)
    (A : ι → Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hdeck : ∀ i u, M.halfPlaneCover (A i • u) = M.halfPlaneCover u) :
    ∃ W : ι → FreeGroup (StandardLabels g),
      ∀ (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m)
        (f : X ≃ₜ m.carrier),
        ContinuousMap.Homotopic (ContinuousMap.ofClass f) m.markingMap →
        ∃ F : ℍ ≃ₜ ℍ,
          (∀ u, P.model.halfPlaneCover (F u) = f (M.halfPlaneCover u)) ∧
          ∀ i u, F (A i • u) =
            (FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) (W i)) • F u := by
  classical
  obtain ⟨z₀, hz₀⟩ := M.halfPlaneCover_surjective (e.symm (boundaryBase g).val)
  have hword (i : ι) :=
    exists_fixed_original_word_intertwining_marking_lifts (hg := hg) (e := e)
      M (A i) (hdeck i) z₀ hz₀
  choose W hW using hword
  refine ⟨W, ?_⟩
  intro m P f hhom
  let := R.toRiemannAtlas.toChartedSpace
  let := m.surface.toRiemannAtlas.toChartedSpace
  let := R.toRiemannSurface.t2Space
  let := R.toRiemannSurface.connectedSpace
  let := m.surface.toRiemannSurface.t2Space
  let := m.surface.toRiemannSurface.connectedSpace
  obtain ⟨Γ₀, _hΓ₀, hp₀⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨Γ₁, _hΓ₁, hp₁⟩ := P.model.exists_halfPlaneCover_uniformization
  obtain ⟨L, hL, hL₀⟩ := LiZhongQC.exists_lift hp₀ hp₁ m.marking.toHomeomorph
    z₀ P.liftBase (by rw [hz₀]; exact P.liftBase_proj)
  let h : X ≃ₜ X := f.trans m.marking.toHomeomorph.symm
  have hhid : ContinuousMap.Homotopic (ContinuousMap.ofClass h) (ContinuousMap.id X) := by
    have H := (ContinuousMap.Homotopic.refl
      (ContinuousMap.ofClass m.marking.toHomeomorph.symm)).comp hhom
    have hright : (ContinuousMap.ofClass m.marking.toHomeomorph.symm).comp m.markingMap =
        ContinuousMap.id X := by
      ext x
      exact m.marking.toHomeomorph.symm_apply_apply x
    rw [hright] at H
    exact H
  obtain ⟨H, hH, hcomm⟩ := M.exists_equivariant_halfPlane_lift_of_homotopic_id h hhid
  refine ⟨H.trans L, ?_, ?_⟩
  · intro u
    change P.model.halfPlaneCover (L (H u)) = f (M.halfPlaneCover u)
    rw [hL, hH]
    exact m.marking.toHomeomorph.apply_symm_apply _
  · intro i u
    change L (H (A i • u)) = _
    rw [hcomm (A i) (hdeck i)]
    exact hW i m P L hL hL₀ (H u)

end LowDimensionalTopology.Geometry.Teichmuller
