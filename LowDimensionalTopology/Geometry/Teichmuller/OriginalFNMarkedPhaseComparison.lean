module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicShortestSeamTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCuffPhase

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

/-- Actual whole intrinsic identity comparisons preserving cuff-copy
labels identify the two specified realizations' selected original global
feet. The shortest image and actual endpoint uniqueness are proved from
the original record fields, rather than assumed as foot certificates. -/
theorem OriginalFNRealization.foot_values_eq_of_intrinsic_identity_comparisons
    {Y : Type} [TopologicalSpace Y] {S : ClosedRiemannSurface Y}
    {N P : HyperbolicSurfaceModel S.toRiemannSurface}
    {g : ℕ} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization N inc) (E : OriginalFNRealization P inc)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hF : ∀ a, RiemannAnalyticMap (D.pants a).riemannSurface.toRiemannAtlas
      (E.pants a).riemannSurface.toRiemannAtlas (F a))
    (hK : ∀ a, F a '' (D.pants a).kernel = (E.pants a).kernel)
    (hlabel : ∀ a i, F a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve)
    (hprojection : ∀ a x, (E.pants a).projection (F a x) = (D.pants a).projection x)
    (s : Fin (3 * g - 3) × Fin 2) : (D.foot s).val = (E.foot s).val := by
  let a := (inc.copy s).1
  have hends := (D.pants a).shortest_c1_seam_endpoints_eq_of_analytic_comparison
    (E.pants a) (F a) (hF a) (hK a) (hlabel a) (inc.copy s).2 (inc.other s) (inc.other_ne s).symm
    (D.seam s) (E.seam s) (D.seam_start s) (D.seam_end s) (E.seam_start s) (E.seam_end s)
    (D.seam_minimal s) (E.seam_minimal s)
  calc
    (D.foot s).val = (D.pants a).projection ((D.seam s).curve 0) := rfl
    _ = (E.pants a).projection (F a ((D.seam s).curve 0)) := (hprojection a _).symm
    _ = (E.pants a).projection ((E.seam s).curve 0) := congrArg (E.pants a).projection hends.1
    _ = (E.foot s).val := rfl

/-- On the same actual marked target, genuine whole analytic intrinsic
identity comparisons with the prescribed copy labels imply equality of
the two complete original FN phase records. Cuff models and clocks may
differ; both the actual selected feet and their full BV phases are derived. -/
theorem OriginalFNMarkedTransport.phase_eq_of_intrinsic_identity_comparisons
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    {D₀ : OriginalFNRealization M inc} {m : MarkedRiemannSurface.{0,0} R}
    {N P : HyperbolicSurfaceModel m.surface.toRiemannSurface}
    {D : OriginalFNRealization N inc} {E : OriginalFNRealization P inc}
    (t : OriginalFNMarkedTransport D₀ m D) (u : OriginalFNMarkedTransport D₀ m E)
    (F : ∀ a, (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hF : ∀ a, RiemannAnalyticMap (D.pants a).riemannSurface.toRiemannAtlas
      (E.pants a).riemannSurface.toRiemannAtlas (F a))
    (hK : ∀ a, F a '' (D.pants a).kernel = (E.pants a).kernel)
    (hlabel : ∀ a i, F a '' range ((D.pants a).cuff i).curve = range ((E.pants a).cuff i).curve)
    (hprojection : ∀ a x, (E.pants a).projection (F a x) = (D.pants a).projection x)
    (j : Fin (3 * g - 3)) : D.phase j = E.phase j := by
  have hfeet := D.foot_values_eq_of_intrinsic_identity_comparisons E F hF hK hlabel hprojection
  have h₀ : t.cuffFoot u j (D.foot (j, 0)) = E.foot (j, 0) := Subtype.ext (hfeet (j, 0))
  have h₁ : t.cuffFoot u j (D.foot (j, 1)) = E.foot (j, 1) := Subtype.ext (hfeet (j, 1))
  have hphase := t.cuff_phase_eq u j (D.foot (j, 0)) (D.foot (j, 1))
  rw [h₀, h₁] at hphase
  exact hphase

end LowDimensionalTopology.Geometry.Teichmuller
