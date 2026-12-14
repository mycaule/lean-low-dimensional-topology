module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPantsProjectedCuffPeriods
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularReflectedOriginalGeodesics
/-! The literal intrinsic projection produces genuine original ambient
closed geodesics with the SAME clocks. This directly reuses the general
covering-isometry image theorem, which allows arbitrary maps between the
actual quotient surfaces. The record's cuffMap proves their whole period
circles embedded; the exact prescribed global images, all original BV
prefixes, and whole lengths are retained. No projected-geodesic, clock,
length, or once-traversal certificate is supplied. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {C : Set X}
  {globalCuff : Fin 3 → OriginalClosedGeodesic M}

theorem OriginalFNIntrinsicPants.projected_cuff_as_original_geodesic
    (D : OriginalFNIntrinsicPants M C globalCuff)
    (S : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hS : ∀ u : ℍ, D.projection (D.model.halfPlaneCover u) = M.halfPlaneCover (S • u))
    (i : Fin 3) :
    ∃ q : OriginalClosedGeodesic M,
      (∀ t : ℝ, q.curve t = D.projection ((D.cuff i).curve t)) ∧
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧
      range q.curve = range (globalCuff i).curve ∧
      (∀ u : I, M.rectifiableCurveLength (originalCuffPrefixPiece q u) =
        D.model.rectifiableCurveLength (originalCuffPrefixPiece (D.cuff i) u)) ∧
      q.length = (D.cuff i).length := by
  obtain ⟨q, hq, hprefix, hlength⟩ := D.model.exists_image_original_closed_geodesic
    M D.projection (hSLIsometry S) (fun u => (hS u).symm) (D.cuff i)
  have hcircle (t : AddCircle (1 : ℝ)) :
      q.periodic.lift t = D.projection ((D.cuff i).periodic.lift t) := by
    induction t using QuotientAddGroup.induction_on with
    | H t => exact hq t
  have hinj : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) := by
    intro s t hst
    apply D.projection_periodic_cuff_injective i
    change D.projection ((D.cuff i).periodic.lift s) = D.projection ((D.cuff i).periodic.lift t)
    rw [← hcircle s, ← hcircle t]
    exact hst
  have hrange : range q.curve = D.projection '' range (D.cuff i).curve := by
    rw [show q.curve = D.projection ∘ (D.cuff i).curve from funext hq, range_comp]
  exact ⟨q, hq, hinj, hrange.trans (D.projection_image_cuff i), hprefix, hlength⟩

theorem OriginalFNIntrinsicPants.exists_actual_projected_cuffs
    (D : OriginalFNIntrinsicPants M C globalCuff) :
    ∃ S : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      (∀ u : ℍ, D.projection (D.model.halfPlaneCover u) = M.halfPlaneCover (S • u)) ∧
      ∀ i : Fin 3, ∃ q : OriginalClosedGeodesic M,
        (∀ t : ℝ, q.curve t = D.projection ((D.cuff i).curve t)) ∧
        Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧
        range q.curve = range (globalCuff i).curve ∧
        (∀ u : I, M.rectifiableCurveLength (originalCuffPrefixPiece q u) =
          D.model.rectifiableCurveLength (originalCuffPrefixPiece (D.cuff i) u)) ∧
        q.length = (D.cuff i).length := by
  obtain ⟨S, hS⟩ := D.exists_projection_realSL
  exact ⟨S, hS, D.projected_cuff_as_original_geodesic S hS⟩
end LowDimensionalTopology.Geometry.Teichmuller
