/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCuffInvariants
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffOrientedFreeClass

/-! At the same actual marked target, compatible original realizations
have the same full BV phase on each pair of the same actual global cuff
points, even with different uniformization models. Their actual selected
seam feet still require separate intrinsic component and copy geometry. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic LiZhongQC
namespace OriginalFNMarkedTransport
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
  {D₀ : OriginalFNRealization M inc} {m : MarkedRiemannSurface.{0,0} R}
  {N P : HyperbolicSurfaceModel m.surface.toRiemannSurface}
  {D : OriginalFNRealization N inc} {E : OriginalFNRealization P inc}

/-- The same actual point of the prescribed global cuff in two compatible
realizations at the same marked target, with arbitrary target models. -/
def cuffFoot
    (t : OriginalFNMarkedTransport D₀ m D) (u : OriginalFNMarkedTransport D₀ m E)
    (j : Fin (3 * g - 3)) (a : range (D.cuff j).curve) : range (E.cuff j).curve :=
  ⟨a.val, (t.cuff_trace_and_length_eq u j).1 ▸ a.property⟩

/-- Two compatible original realizations at the same actual marked target
have exactly the same full BV phase on every pair of the same actual global
cuff points. No clock orientation, equality of target models, or phase law
is assumed. Their actual selected seam feet are a separate geometric issue. -/
theorem cuff_phase_eq
    (t : OriginalFNMarkedTransport D₀ m D) (u : OriginalFNMarkedTransport D₀ m E)
    (j : Fin (3 * g - 3)) (a₀ a₁ : range (D.cuff j).curve) :
    originalCuffTwistPhase (D.cuff j) (D.simple j) a₀ a₁ =
      originalCuffTwistPhase (E.cuff j) (E.simple j)
        (t.cuffFoot u j a₀) (t.cuffFoot u j a₁) := by
  let := m.surface.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := N.exists_halfPlaneCover_uniformization
  obtain ⟨Δ, _hΔ, hq⟩ := P.exists_halfPlaneCover_uniformization
  obtain ⟨ι, hcover⟩ := m.surface.toRiemannSurface.exists_covering_isometry hp hq
  obtain ⟨q, hqsimple, hpoint, _htrace, _hlen⟩ :=
    (D.cuff j).exists_simple_image_of_covering_isometry (D.simple j)
      (Homeomorph.refl m.carrier) ι hcover
  have hqd : FreelyHomotopic q.toLoop (D.cuff j).toLoop :=
    s30b_fh_of_eq (fun a => hpoint a)
  have hfree := s30b_fh_trans hqd (t.cuff_freelyHomotopic u j)
  let b₀ := originalCuffMappedFoot (D.cuff j) q id hpoint a₀
  let b₁ := originalCuffMappedFoot (D.cuff j) q id hpoint a₁
  have htransport := (originalCuffTwistPhase_of_covering_isometry (D.cuff j) q
    (D.simple j) hqsimple id ι hcover hpoint).2 a₀ a₁
  have hphase := q.phase_eq_of_freelyHomotopic (E.cuff j) hqsimple (E.simple j) hfree b₀ b₁
  have hfoot₀ : originalCuffSameTraceFoot q (E.cuff j)
      (q.trace_eq_of_freelyHomotopic_general (E.cuff j) hfree) b₀ = t.cuffFoot u j a₀ := Subtype.ext rfl
  have hfoot₁ : originalCuffSameTraceFoot q (E.cuff j)
      (q.trace_eq_of_freelyHomotopic_general (E.cuff j) hfree) b₁ = t.cuffFoot u j a₁ := Subtype.ext rfl
  rw [hfoot₀, hfoot₁] at hphase
  exact htransport.symm.trans hphase

end OriginalFNMarkedTransport
end LowDimensionalTopology.Geometry.Teichmuller
