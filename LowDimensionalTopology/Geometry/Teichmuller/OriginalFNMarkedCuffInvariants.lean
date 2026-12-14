/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Statements.Teichmuller.OriginalFNTwistPhaseAnalytic
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.UniformizationCoveringIsometry
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsIsometricTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicNoncompactUniqueness
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicTraceLength

/-! At a fixed actual marked target, every compatible original FN
realization has the same prescribed oriented cuff free classes, actual cuff
traces and full original BV lengths, independently of its uniformization
model. Intrinsic copy/seed identifications and actual seam-foot transport
remain separate requirements for full marked choice independence. -/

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

/-- Two actual compatible realizations at the same original marked target
have the same oriented full cuff free classes, including when their actual
uniformization models differ. -/
theorem cuff_freelyHomotopic
    (t : OriginalFNMarkedTransport D₀ m D) (u : OriginalFNMarkedTransport D₀ m E)
    (j : Fin (3 * g - 3)) : FreelyHomotopic (D.cuff j).toLoop (E.cuff j).toLoop :=
  s30b_fh_trans (s30b_fh_symm (t.cuff_orientation j)) (u.cuff_orientation j)

/-- Every pair of compatible realizations at the same actual marked target
has identical prescribed global cuff traces and full original BV lengths.
The actual covering isometry and the original geodesic image are produced
internally; no equality of target models or cuff clocks is assumed. This
alone does not identify their intrinsic copy choices or actual seam feet. -/
theorem cuff_trace_and_length_eq
    (t : OriginalFNMarkedTransport D₀ m D) (u : OriginalFNMarkedTransport D₀ m E)
    (j : Fin (3 * g - 3)) :
    range (D.cuff j).curve = range (E.cuff j).curve ∧ (D.cuff j).length = (E.cuff j).length := by
  let := m.surface.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := N.exists_halfPlaneCover_uniformization
  obtain ⟨Δ, _hΔ, hq⟩ := P.exists_halfPlaneCover_uniformization
  obtain ⟨ι, hcover⟩ := m.surface.toRiemannSurface.exists_covering_isometry hp hq
  obtain ⟨q, hqsimple, hpoint, htrace, hlen⟩ :=
    (D.cuff j).exists_simple_image_of_covering_isometry (D.simple j)
      (Homeomorph.refl m.carrier) ι hcover
  have hqd : FreelyHomotopic q.toLoop (D.cuff j).toLoop :=
    s30b_fh_of_eq (fun a => hpoint a)
  have hqe := q.trace_eq_of_freelyHomotopic_general (E.cuff j)
    (s30b_fh_trans hqd (t.cuff_freelyHomotopic u j))
  have hqD : range q.curve = range (D.cuff j).curve := by simpa using htrace
  exact ⟨hqD.symm.trans hqe,
    hlen.symm.trans (q.length_eq_of_simple_trace_eq (E.cuff j) hqsimple (E.simple j) hqe)⟩

end OriginalFNMarkedTransport
end LowDimensionalTopology.Geometry.Teichmuller
