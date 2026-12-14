/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.RealSLGermContinuation
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffPositiveClock
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffIsometricTransport

/-! Actual original full BV lengths and ordered foot phases are preserved
by a positive local isometry on a connected covering region containing one
complete cuff lift. Only that region needs a covering square. The original
curve and its whole parameter period remain unchanged. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane unitInterval MatrixGroups

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : RiemannSurface X} {S : RiemannSurface Y}
  {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}

private theorem cuff_axis_smul_geodesic_param (A : SL(2, ℝ))
    {γ : ℝ → ℍ} (hγ : IsHGeodesicParam γ) :
    IsHGeodesicParam (fun t => A • γ t) := by
  obtain ⟨L, hL⟩ := exists_halfPlaneLine_of_isHLine hγ.2
  obtain ⟨K, hK⟩ :=
    LowDimensionalTopology.Geometry.Hyperbolic.Isometry.halfPlane_image_hLine
      (hSLIsometry A).isometry L
  refine ⟨(hSLIsometry A).isometry.comp hγ.1, ?_⟩
  have he : range (fun t => A • γ t) = K.carrier := by
    change range ((hSLIsometry A : ℍ → ℍ) ∘ γ) = K.carrier
    rw [range_comp, ← hL, hK]
  exact he.symm ▸ K.isHLine

/-- The actual complete source cuff lift lies in the connected local
isometry region. Every original BV prefix therefore has the same length. -/
theorem originalCuffPrefixPiece_length_of_realSL_germs_on_covering_line
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (L : HalfPlaneLine) (haxis : range q.curve = M.halfPlaneCover '' L.carrier)
    {U : Set ℍ} (hU : IsPreconnected U) (hLU : L.carrier ⊆ U)
    (G : ℍ → ℍ)
    (hgerm : ∀ z ∈ U, ∃ A : SL(2, ℝ), (fun w : ℍ => A • w) =ᶠ[𝓝 z] G)
    (F : X → Y) (hcover : ∀ z ∈ U, N.halfPlaneCover (G z) = F (M.halfPlaneCover z))
    (hcurve : ∀ t, r.curve t = F (q.curve t)) (u : I) :
    N.rectifiableCurveLength (originalCuffPrefixPiece r u) =
      M.rectifiableCurveLength (originalCuffPrefixPiece q u) := by
  obtain ⟨γ, κ, hγ, hγrange, hκc, hκm, hproj, _hperiod⟩ :=
    q.exists_arclength_coordinate_on_covering_line hq L haxis
  have hγU (s : ℝ) : γ s ∈ U := hLU (hγrange ▸ mem_range_self s)
  obtain ⟨A, hA⟩ := exists_realSL_eqOn_of_germs hU ⟨γ 0, hγU 0⟩ G hgerm
  have hδ := cuff_axis_smul_geodesic_param A hγ
  have hrproj (t : ℝ) : N.halfPlaneCover (A • γ (κ t)) = r.curve t := by
    have heq : A • γ (κ t) = G (γ (κ t)) := hA (hγU (κ t))
    rw [heq, hcover _ (hγU (κ t)), hproj, hcurve]
  rw [originalCuffPrefixPiece_length_of_arclength_coordinate r hδ hκc hκm hrproj,
    originalCuffPrefixPiece_length_of_arclength_coordinate q hγ hκc hκm hproj]

/-- This is equality of the full original BV period, including its actual
traversal multiplicity, rather than equality of a primitive trace length. -/
theorem originalCuff_length_of_realSL_germs_on_covering_line
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (L : HalfPlaneLine) (haxis : range q.curve = M.halfPlaneCover '' L.carrier)
    {U : Set ℍ} (hU : IsPreconnected U) (hLU : L.carrier ⊆ U)
    (G : ℍ → ℍ)
    (hgerm : ∀ z ∈ U, ∃ A : SL(2, ℝ), (fun w : ℍ => A • w) =ᶠ[𝓝 z] G)
    (F : X → Y) (hcover : ∀ z ∈ U, N.halfPlaneCover (G z) = F (M.halfPlaneCover z))
    (hcurve : ∀ t, r.curve t = F (q.curve t)) : r.length = q.length := by
  rw [← originalCuffPrefixPiece_one_length r, ← originalCuffPrefixPiece_one_length q]
  exact originalCuffPrefixPiece_length_of_realSL_germs_on_covering_line
    q r hq L haxis hU hLU G hgerm F hcover hcurve 1

/-- A connected covering strip of genuine positive Mobius germs preserves
all ordered actual foot phases, with the same complete original period. -/
theorem originalCuffTwistPhase_of_realSL_germs_on_covering_line
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y))
    (L : HalfPlaneLine) (haxis : range q.curve = M.halfPlaneCover '' L.carrier)
    {U : Set ℍ} (hU : IsPreconnected U) (hLU : L.carrier ⊆ U)
    (G : ℍ → ℍ)
    (hgerm : ∀ z ∈ U, ∃ A : SL(2, ℝ), (fun w : ℍ => A • w) =ᶠ[𝓝 z] G)
    (F : X → Y) (hcover : ∀ z ∈ U, N.halfPlaneCover (G z) = F (M.halfPlaneCover z))
    (hcurve : ∀ t, r.curve t = F (q.curve t)) :
    r.length = q.length ∧ ∀ c₀ c₁ : range q.curve,
      originalCuffTwistPhase r hr (originalCuffMappedFoot q r F hcurve c₀)
        (originalCuffMappedFoot q r F hcurve c₁) = originalCuffTwistPhase q hq c₀ c₁ := by
  have hp := originalCuffPrefixPiece_length_of_realSL_germs_on_covering_line
    q r hq L haxis hU hLU G hgerm F hcover hcurve
  have hlen := originalCuff_length_of_realSL_germs_on_covering_line
    q r hq L haxis hU hLU G hgerm F hcover hcurve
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
    exact congrArg ENNReal.toReal (hp _)
  refine ⟨hlen, fun c₀ c₁ => ?_⟩
  unfold originalCuffTwistPhase originalCuffSignedDisplacement
  rw [hlen, hcoord c₁, hcoord c₀]

end LowDimensionalTopology.Geometry.Surfaces
