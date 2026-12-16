/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCopyComparison
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedPhaseComparison

/-! Compatible original FN realizations at a fixed actual marked target
have the same selected feet and full BV phases, even with different given
models, intrinsic seed choices, cuff parametrizations and seam choices.
The actual analytic copy comparisons are produced internally. This proves
the choice-independence conjunct of the original analytic-phase contract;
geometric family existence, representative independence and real
analyticity of the entire Fricke-image phase are separate assertions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic

namespace OriginalFNMarkedTransport
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
  {D₀ : OriginalFNRealization M inc} {m : MarkedRiemannSurface.{0,0} R}
  {N P : HyperbolicSurfaceModel m.surface.toRiemannSurface}
  {D : OriginalFNRealization N inc} {E : OriginalFNRealization P inc}

/-- At the same marked target, every pair of compatible original
realizations has exactly the same prescribed actual global seam feet.
All intrinsic copy matching is supplied by the original marked transports. -/
theorem foot_values_eq_of_same_marked
    (t : OriginalFNMarkedTransport D₀ m D) (u : OriginalFNMarkedTransport D₀ m E)
    (s : Fin (3 * g - 3) × Fin 2) : (D.foot s).val = (E.foot s).val := by
  classical
  choose F hF using fun a => t.exists_intrinsic_copy_comparison u a
  exact D.foot_values_eq_of_intrinsic_identity_comparisons E F
    (fun a => (hF a).1) (fun a => (hF a).2.2.1)
    (fun a => (hF a).2.2.2.2.1) (fun a => (hF a).2.1) s

/-- All admissible original cuff clocks and intrinsic seam choices give
the same full original BV phase at the same actual marked target. -/
theorem phase_eq_of_same_marked
    (t : OriginalFNMarkedTransport D₀ m D) (u : OriginalFNMarkedTransport D₀ m E)
    (j : Fin (3 * g - 3)) : D.phase j = E.phase j := by
  have h₀ : t.cuffFoot u j (D.foot (j, 0)) = E.foot (j, 0) :=
    Subtype.ext (t.foot_values_eq_of_same_marked u (j, 0))
  have h₁ : t.cuffFoot u j (D.foot (j, 1)) = E.foot (j, 1) :=
    Subtype.ext (t.foot_values_eq_of_same_marked u (j, 1))
  have hphase := t.cuff_phase_eq u j (D.foot (j, 0)) (D.foot (j, 1))
  rw [h₀, h₁] at hphase
  exact hphase

/-- Both complete original cuff BV lengths and original circle phases
are independent of all compatible realization choices at a fixed marked target. -/
theorem length_phase_eq_of_same_marked
    (t : OriginalFNMarkedTransport D₀ m D) (u : OriginalFNMarkedTransport D₀ m E)
    (j : Fin (3 * g - 3)) :
    (D.cuff j).length = (E.cuff j).length ∧ D.phase j = E.phase j :=
  ⟨(t.cuff_trace_and_length_eq u j).2, t.phase_eq_of_same_marked u j⟩

end OriginalFNMarkedTransport

/-- The complete original `hchoices` clause holds for every existing
geometric family. This theorem supplies choice independence, without
assuming a preferred model, clock, intrinsic copy or shortest seam. -/
theorem originalFNGeometricFamily_choice_independent
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X} {g : ℕ}
    {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m))
    (D₀ : OriginalFNRealization M inc) (A : OriginalFNGeometricFamily hA D₀) :
    ∀ (m : MarkedRiemannSurface.{0,0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_t : OriginalFNMarkedTransport D₀ m D),
      ∀ j, (A m).1.phase j = D.phase j := by
  intro m N D t j
  exact (A m).2.phase_eq_of_same_marked t j

end LowDimensionalTopology.Geometry.Teichmuller
