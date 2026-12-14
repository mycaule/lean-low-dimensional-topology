module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffArclength
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.IsometryClassification

/-!
# Full BV cuff phase under an actual isometry between two covering models

The original curves may use arbitrary clocks. A genuine isometry of the two
half-plane covers and the actual pointwise curve correspondence transport
all literal BV prefixes, the complete period, and the same two ordered feet.
No choice of arclength clock or phase equation is an input. This is the
cross-model transport needed for literal reflected target realizations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped unitInterval UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open LowDimensionalTopology.Geometry.Hyperbolic

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
  {RY : RiemannSurface Y} {RZ : RiemannSurface Z}
  {B : HyperbolicSurfaceModel RY} {C : HyperbolicSurfaceModel RZ}

private theorem isHGeodesicParam_comp_isometry (ι : ℍ ≃ᵢ ℍ)
    {γ : ℝ → ℍ} (hγ : IsHGeodesicParam γ) :
    IsHGeodesicParam (fun t => ι (γ t)) := by
  obtain ⟨L, hL⟩ := exists_halfPlaneLine_of_isHLine hγ.2
  obtain ⟨K, hK⟩ :=
    LowDimensionalTopology.Geometry.Hyperbolic.Isometry.halfPlane_image_hLine ι.isometry L
  refine ⟨ι.isometry.comp hγ.1, ?_⟩
  have he : range (fun t => ι (γ t)) = K.carrier := by
    change range ((ι : ℍ → ℍ) ∘ γ) = K.carrier
    rw [range_comp, ← hL, hK]
  exact he.symm ▸ K.isHLine

/-- The same actual foot transported by the given pointwise curve map. -/
def originalCuffMappedFoot (q : OriginalClosedGeodesic B) (r : OriginalClosedGeodesic C)
    (F : Y → Z) (hcurve : ∀ t, r.curve t = F (q.curve t))
    (c : range q.curve) : range r.curve :=
  ⟨F c.val, by obtain ⟨t, ht⟩ := c.property; exact ⟨t, (hcurve t).trans (congrArg F ht)⟩⟩

/-- Actual covering isometry preserves every literal original BV prefix. -/
theorem originalCuffPrefixPiece_length_of_covering_isometry
    (q : OriginalClosedGeodesic B) (r : OriginalClosedGeodesic C)
    (F : Y → Z) (ι : ℍ ≃ᵢ ℍ)
    (hcover : ∀ z, C.halfPlaneCover (ι z) = F (B.halfPlaneCover z))
    (hcurve : ∀ t, r.curve t = F (q.curve t)) (u : I) :
    C.rectifiableCurveLength (originalCuffPrefixPiece r u) =
      B.rectifiableCurveLength (originalCuffPrefixPiece q u) := by
  obtain ⟨γ, κ, hγ, hκc, hκm, hproj, _hp⟩ := q.exists_actual_arclength_coordinate
  have hδ := isHGeodesicParam_comp_isometry ι hγ
  have hpr (t : ℝ) : C.halfPlaneCover (ι (γ (κ t))) = r.curve t := by
    rw [hcover, hproj, hcurve]
  rw [originalCuffPrefixPiece_length_of_arclength_coordinate r hδ hκc hκm hpr,
    originalCuffPrefixPiece_length_of_arclength_coordinate q hγ hκc hκm hproj]

/-- Full period and the phase of the same ordered actual feet are transported
without an additional clock or phase certificate. -/
theorem originalCuffTwistPhase_of_covering_isometry
    (q : OriginalClosedGeodesic B) (r : OriginalClosedGeodesic C)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → Y))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Z))
    (F : Y → Z) (ι : ℍ ≃ᵢ ℍ)
    (hcover : ∀ z, C.halfPlaneCover (ι z) = F (B.halfPlaneCover z))
    (hcurve : ∀ t, r.curve t = F (q.curve t)) :
    r.length = q.length ∧ ∀ c₀ c₁ : range q.curve,
      originalCuffTwistPhase r hr (originalCuffMappedFoot q r F hcurve c₀)
        (originalCuffMappedFoot q r F hcurve c₁) = originalCuffTwistPhase q hq c₀ c₁ := by
  have hlen : r.length = q.length := by
    rw [← originalCuffPrefixPiece_one_length r, ← originalCuffPrefixPiece_one_length q]
    exact originalCuffPrefixPiece_length_of_covering_isometry q r F ι hcover hcurve 1
  have htime (c : range q.curve) :
      originalCuffPointTime r hr (originalCuffMappedFoot q r F hcurve c) =
        originalCuffPointTime q hq c := by
    apply ((originalCuffPointTime_existsUnique r hr
      (originalCuffMappedFoot q r F hcurve c)).choose_spec.2 _ ?_).symm
    rw [hcurve, originalCuffPointTime_spec]
    rfl
  have hcoord (c : range q.curve) :
      originalCuffLengthCoordinate r hr (originalCuffMappedFoot q r F hcurve c) =
        originalCuffLengthCoordinate q hq c := by
    unfold originalCuffLengthCoordinate
    simp only [htime]
    exact congrArg ENNReal.toReal
      (originalCuffPrefixPiece_length_of_covering_isometry q r F ι hcover hcurve _)
  refine ⟨hlen, fun c₀ c₁ => ?_⟩
  unfold originalCuffTwistPhase originalCuffSignedDisplacement
  rw [hlen, hcoord c₁, hcoord c₀]

end LowDimensionalTopology.Geometry.Surfaces
