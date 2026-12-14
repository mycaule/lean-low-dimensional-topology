/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAnalyticRealCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCuffPermutationIsometry

/-! The length part of marked FN rigidity retains every actual intrinsic
boundary copy. Equality of the original real coordinates supplies full global
BV length equality through the actual marking free classes; no phase or
geometric-family compatibility premise is needed for this length step. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

/-- Equal full global cuff lengths give equal intrinsic cuff lengths at
all literal incidence labels, including the two labels of a self-gluing. -/
theorem OriginalFNRealization.intrinsic_cuff_lengths_eq_of_cuff_lengths
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : ClosedRiemannSurface X} {S : ClosedRiemannSurface Y}
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    {N : HyperbolicSurfaceModel S.toRiemannSurface}
    {g : ℕ} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (E : OriginalFNRealization N inc)
    (hlen : ∀ j, (D.cuff j).length = (E.cuff j).length)
    (a : Fin (2 * g - 2)) (i : Fin 3) :
    ((D.pants a).cuff i).length = ((E.pants a).cuff i).length := by
  calc
    ((D.pants a).cuff i).length = (D.cuff (inc.copy.symm (a, i)).1).length :=
      (D.pants a).cuff_length_eq_global (fun k => D.simple (inc.copy.symm (a, k)).1) i
    _ = (E.cuff (inc.copy.symm (a, i)).1).length := hlen _
    _ = ((E.pants a).cuff i).length :=
      ((E.pants a).cuff_length_eq_global (fun k => E.simple (inc.copy.symm (a, k)).1) i).symm

/-- The exact real-coordinate equality used by marked FN rigidity already
implies full BV length equality for any two actual transported realizations.
The complete real-angle branch is retained in the premise; only its length
projection is used in this conclusion. -/
theorem OriginalFNRealization.cuff_lengths_eq_of_real_coordinates
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (D₀ : OriginalFNRealization M inc)
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (m n : MarkedRiemannSurface.{0, 0} R)
    (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
    (P : HyperbolicSurfaceModel n.surface.toRiemannSurface)
    (D : OriginalFNRealization N inc) (E : OriginalFNRealization P inc)
    (tD : OriginalFNMarkedTransport D₀ m D) (tE : OriginalFNMarkedTransport D₀ n E)
    (hcoord :
      originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
        ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
          ⟨TeichmullerSpace.mk m, rfl⟩⟩ =
      originalFNRealCoordinateMap R hg hgenus hA hAlt D₀ Θ
        ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk n),
          ⟨TeichmullerSpace.mk n, rfl⟩⟩)
    (j : Fin (3 * g - 3)) : (D.cuff j).length = (E.cuff j).length := by
  let := R.compactSpace
  have hlength := congrArg (fun v :
      (Fin (3 * g - 3) → Set.Ioi (0 : ℝ)) × (Fin (3 * g - 3) → ℝ) => (v.1 j : ℝ)) hcoord
  change frickeGeodesicLength R hg hgenus hA hAlt (D₀.cuff j).toLoop _ =
    frickeGeodesicLength R hg hgenus hA hAlt (D₀.cuff j).toLoop _ at hlength
  have hm := frickeGeodesicLength_coordinates_eq R hg hgenus hA hAlt (D₀.cuff j).toLoop
    m N (D.cuff j) (tD.cuff_orientation j)
  have hn := frickeGeodesicLength_coordinates_eq R hg hgenus hA hAlt (D₀.cuff j).toLoop
    n P (E.cuff j) (tE.cuff_orientation j)
  have hreal : (D.cuff j).length.toReal = (E.cuff j).length.toReal :=
    hm.symm.trans (hlength.trans hn)
  calc
    (D.cuff j).length = ENNReal.ofReal (D.cuff j).length.toReal :=
      (ENNReal.ofReal_toReal (ne_of_lt (ENNReal.toReal_pos_iff.mp (D.cuff j).length_toReal_pos).2)).symm
    _ = ENNReal.ofReal (E.cuff j).length.toReal := congrArg ENNReal.ofReal hreal
    _ = (E.cuff j).length :=
      ENNReal.ofReal_toReal (ne_of_lt (ENNReal.toReal_pos_iff.mp (E.cuff j).length_toReal_pos).2)

end LowDimensionalTopology.Geometry.Teichmuller
