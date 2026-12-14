/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsHomotopicComponent
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCuffInvariants

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic
namespace OriginalFNMarkedTransport
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
  {D₀ : OriginalFNRealization M inc} {m : MarkedRiemannSurface.{0,0} R}
  {N P : HyperbolicSurfaceModel m.surface.toRiemannSurface}
  {D : OriginalFNRealization N inc} {E : OriginalFNRealization P inc}

/-- The actual indexed pants components at a fixed original marked target
are independent of the full compatible realization and uniformizing model. -/
theorem component_eq_of_same_marked
    (t : OriginalFNMarkedTransport D₀ m D) (u : OriginalFNMarkedTransport D₀ m E)
    (a : Fin (2 * g - 2)) : (D.component a).val = (E.component a).val := by
  let := m.surface.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := N.exists_halfPlaneCover_uniformization
  obtain ⟨Δ, _hΔ, hq⟩ := P.exists_halfPlaneCover_uniformization
  obtain ⟨ι, hcover⟩ := m.surface.toRiemannSurface.exists_covering_isometry hp hq
  have hD : IsHyperbolicPairOfPants P (D.component a).val := by
    have hd := (D.pants a).pants.map_covering_isometry (Homeomorph.refl m.carrier) ι hcover
    change IsHyperbolicPairOfPants P (id '' (D.component a).val) at hd
    rwa [image_id] at hd
  let h : m.carrier ≃ₜ m.carrier := t.map.symm.trans u.map
  have hPQ : h '' (D.component a).val = (E.component a).val := by
    calc
      h '' (D.component a).val = h '' (t.map '' (D₀.component a).val) :=
        congrArg (fun V : Set m.carrier => h '' V) (t.component_image a).symm
      _ = u.map '' (D₀.component a).val := by
        rw [image_image]
        congr 1
        funext x
        exact congrArg u.map (t.map.symm_apply_apply x)
      _ = (E.component a).val := u.component_image a
  have hhom : ContinuousMap.Homotopic (ContinuousMap.ofClass h) (ContinuousMap.id m.carrier) := by
    have H := (u.marking_homotopy.trans t.marking_homotopy.symm).comp
      (ContinuousMap.Homotopic.refl (ContinuousMap.ofClass t.map.symm))
    have hleft : (ContinuousMap.ofClass u.map).comp (ContinuousMap.ofClass t.map.symm) =
        ContinuousMap.ofClass h := rfl
    have hright : (ContinuousMap.ofClass t.map).comp (ContinuousMap.ofClass t.map.symm) =
        ContinuousMap.id m.carrier := by
      ext x
      exact t.map.apply_symm_apply x
    rw [hleft, hright] at H
    exact H
  exact hD.eq_of_homotopic_image P (E.pants a).pants h hhom hPQ

end OriginalFNMarkedTransport
end LowDimensionalTopology.Geometry.Teichmuller
