module

public import LowDimensionalTopology.Geometry.Surfaces.OriginalFNSelectedFootLinearDistance
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNBookLeftCopyTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNBookCoordinates

/-! Geometrically fixed left and right cuff copies turn the actual selected
foot separation into a fixed real linear form in full FN length and twist. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- The signed positive-clock separation from the physical left selected
foot to the physical right selected foot, retaining the original labels. -/
def originalFNLeftRightFootLogSeparation (E : Deck) (u : Fin 2 → ℍ) (left : Fin 2) : ℝ :=
  Real.log (E⁻¹ • u (if left = 0 then 1 else 0)).im - Real.log (E⁻¹ • u left).im

/-- Exchanging the two literal feet reverses the signed separation. -/
theorem originalFNLeftRightFootLogSeparation_eq (E : Deck) (u : Fin 2 → ℍ) (left : Fin 2) :
    originalFNLeftRightFootLogSeparation E u left =
      originalFNBookSideSign left * originalFNFootLogSeparation E u := by
  fin_cases left <;> simp only [originalFNLeftRightFootLogSeparation, originalFNBookSideSign,
    originalFNFootLogSeparation, Fin.zero_eta, Fin.isValue, ite_true, one_mul]
  · norm_num

/-- A real continuous linear functional for the actual cuff displacement. -/
def originalFNCuffFootLinearForm {g : ℕ} (j : Fin (3 * g - 3)) (a b : ℝ) :
    ((Fin (3 * g - 3) → ℝ) × (Fin (3 * g - 3) → ℝ)) →L[ℝ] ℝ :=
  a • ((ContinuousLinearMap.proj j).comp
    (ContinuousLinearMap.snd ℝ (Fin (3 * g - 3) → ℝ) (Fin (3 * g - 3) → ℝ))) +
  b • ((ContinuousLinearMap.proj j).comp
    (ContinuousLinearMap.fst ℝ (Fin (3 * g - 3) → ℝ) (Fin (3 * g - 3) → ℝ)))

@[simp] theorem originalFNCuffFootLinearForm_apply {g : ℕ} (j : Fin (3 * g - 3)) (a b : ℝ)
    (x : (Fin (3 * g - 3) → ℝ) × (Fin (3 * g - 3) → ℝ)) :
    originalFNCuffFootLinearForm j a b x = a * x.2 j + b * x.1 j := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The same fixed original words supply actual left-to-right selected
feet across every marked target. Their signed distance is one fixed real
linear form ±twist plus a fixed half-integral multiple of cuff length. -/
theorem OriginalFNRealization.exists_left_right_fixed_foot_linear_distance
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g) {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc)
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hphase : ∀ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface) (D : OriginalFNRealization N inc)
      (_transport : OriginalFNMarkedTransport D₀ m D) (j : Fin (3 * g - 3)),
      Circle.exp (Θ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j) = D.phase j)
    (j : Fin (3 * g - 3)) :
    ∃ (left : Fin 2) (ε : ℝ) (n : ℤ)
      (w : FreeGroup (StandardLabels g)) (v : Fin 2 → FreeGroup (StandardLabels g)),
      (ε = 1 ∨ ε = -1) ∧ OriginalFNCopyLeftGerm D₀ j left ∧
      (∀ (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m),
        Nonempty (OriginalFNWordFootLift D₀ hg e j w v m P)) ∧
      ∀ (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m)
        (T : OriginalFNWordFootLift D₀ hg e j w v m P)
        (E : OriginalFNPositiveWordFrame (originalFNWordValue P w)),
        OriginalFNCopyLeftGerm T.target j left ∧
        originalFNLeftRightFootLogSeparation E.frame T.foot left =
          ε * originalFNRescaledRealTwistCoordinate R hg hR hA hAlt D₀ Θ
            (originalFNModelFrickePoint hA P) j + (n : ℝ) / 2 * (T.target.cuff j).length.toReal := by
  classical
  obtain ⟨w, v, k, hgeometry, hlinear⟩ :=
    D₀.exists_fixed_selected_foot_linear_distance hg hR hA hAlt Θ hphase j
  obtain ⟨left, hleft, hleftTarget⟩ := originalFNBookLeftCopyTransport_proved D₀
  let c := left j
  let ε := originalFNBookSideSign c
  let n : ℤ := if c = 0 then -(2 * k) else 2 * k
  have hε : ε = 1 ∨ ε = -1 := by
    dsimp only [ε, originalFNBookSideSign]
    split <;> simp
  have hn : (n : ℝ) / 2 = -ε * (k : ℝ) := by
    by_cases hc : c = 0 <;> simp only [n, ε, originalFNBookSideSign, hc, ite_true, ite_false]
    · push_cast
      ring
    · push_cast
      ring
  refine ⟨c, ε, n, w, v, hε, hleft j, hgeometry, ?_⟩
  intro m P T E
  refine ⟨hleftTarget m P.model T.target T.transport j, ?_⟩
  rw [originalFNLeftRightFootLogSeparation_eq, (hlinear m P T E).1, hn]
  change ε * (_ - (k : ℝ) * _) = ε * _ + -ε * (k : ℝ) * _
  ring

end LowDimensionalTopology.Geometry.Teichmuller
