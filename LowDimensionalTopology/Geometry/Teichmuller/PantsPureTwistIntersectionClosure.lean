module

public import LowDimensionalTopology.Geometry.Teichmuller.PantsCostRange
public import LowDimensionalTopology.Geometry.Teichmuller.PantsScaledIntegralTwists
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedTwistIntersectionLimit
public import LowDimensionalTopology.Geometry.Surfaces.FiniteCommonCrossingCurve

/-! Pure real twist costs lie in the original weighted-intersection
closure. Actual integral reindexings transport one common crossing curve. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter

namespace LowDimensionalTopology.Geometry.Teichmuller.PantsSublinearEstimate
open Surfaces Surfaces.HandlePresentation

theorem q_shift_of_homeomorphic_reindexing
    {X J : Type} [TopologicalSpace X] [Fintype J]
    {D : Set (NonnegativeSpectrum X)} {a : J → EssentialSimpleFreeClass X}
    {H : D ≃ₜ ((J → Ioi (0 : ℝ)) × (J → ℝ))} (Q : PantsSublinearEstimate D a H)
    (k : J → ℤ) (e : X ≃ₜ X)
    (he : ∀ x b, (H.symm (shiftPants k x)).val b =
      (H.symm x).val (essentialSimpleFreeClassEquiv e b))
    (x : (J → Ioi (0 : ℝ)) × (J → ℝ)) (b : EssentialSimpleFreeClass X) :
    Q.q b (pantsVector (shiftPants k x)) =
      Q.q (essentialSimpleFreeClassEquiv e b) (pantsVector x) := by
  apply tendsto_nhds_unique (Q.tendsto_scaled_length (shiftPants k x) b)
  refine (Q.tendsto_scaled_length x (essentialSimpleFreeClassEquiv e b)).congr'
    (Eventually.of_forall fun r => ?_)
  dsimp only
  rw [← shiftPants_scale, he]

set_option backward.isDefEq.respectTransparency false in
theorem pure_twist_spectrum_mem_weightedIntersectionClosure
    {X J : Type} [TopologicalSpace X] [Fintype J] [Nonempty J]
    (R : ClosedRiemannSurface X) {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R (Nat.lt_of_succ_le hg) e)
    (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))
    (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hgenus)
    {a : J → EssentialSimpleFreeClass X}
    {H : nativeNonnegativeLengthImage R hg hgenus hA hAlt ≃ₜ
      ((J → Ioi (0 : ℝ)) × (J → ℝ))}
    (Q : PantsSublinearEstimate _ a H)
    (hshift : ∀ k : J → ℤ, ∃ f : X ≃ₜ X, ∀ x b,
      (H.symm (shiftPants k x)).val b = (H.symm x).val (essentialSimpleFreeClassEquiv f b))
    (v : J → ℝ) :
    Q.spectrum (0, v) ∈ closure (range (fun p : Ioi (0 : ℝ) × EssentialSimpleFreeClass X =>
      (weightedIntersectionSpectrum R hg hgenus hGeom p).val)) := by
  classical
  obtain ⟨c, hc⟩ := exists_common_crossing_curve_indexed R hg hgenus hGeom a
  let f := intersectionSpectrum R hg hgenus hGeom c
  have hf : projectivizeNonnegativeSpectrum f ∈ originalThurstonBoundary R hg hgenus hGeom :=
    subset_closure (mem_range_self c)
  have hrem := originalThurstonBoundary_subset_fricke_remainder R hg hgenus hA hAlt hGeom c hf
  have hpositive (j : J) : 0 < (f.val (a j) : ℝ) := by
    change (0 : ℝ) < geometricIntersectionNumber R hg hgenus hGeom c (a j)
    exact_mod_cast hc j
  obtain ⟨x, hx⟩ := Q.scaled_limit_mem_range R hg hgenus hA hAlt c f hrem hpositive
  obtain ⟨k, hk⟩ := exists_scaled_integral_twists_tendsto x v
  choose φ hφ using hshift
  let curve (r : Ioi (0 : ℝ)) := (essentialSimpleFreeClassEquiv (φ (k r))).symm c
  have hprofile (r : Ioi (0 : ℝ)) (b : EssentialSimpleFreeClass X) :
      Q.q b (pantsVector (shiftPants (k r) x)) =
        (geometricIntersectionNumber R hg hgenus hGeom (curve r) b : ℝ) := by
    rw [Q.q_shift_of_homeomorphic_reindexing (k r) (φ (k r)) (hφ (k r))]
    have hcoord := congrArg (fun u : NonnegativeSpectrum X =>
      (u (essentialSimpleFreeClassEquiv (φ (k r)) b) : ℝ)) hx
    change Q.q (essentialSimpleFreeClassEquiv (φ (k r)) b) (pantsVector x) = _ at hcoord
    rw [hcoord]
    have he := geometricIntersectionNumber_homeomorph R R hg hgenus hgenus hGeom hGeom
      (φ (k r)) (curve r) b
    change geometricIntersectionNumber R hg hgenus hGeom
      (essentialSimpleFreeClassEquiv (φ (k r)) ((essentialSimpleFreeClassEquiv (φ (k r))).symm c))
      (essentialSimpleFreeClassEquiv (φ (k r)) b) = _ at he
    rw [Equiv.apply_symm_apply] at he
    exact congrArg (Nat.cast : ℕ → ℝ) he
  have hlim := Q.continuous_spectrum.continuousAt.tendsto.comp hk
  apply mem_closure_of_tendsto hlim
  apply Eventually.of_forall
  intro r
  refine ⟨(⟨r.val⁻¹, inv_pos.mpr r.property⟩, curve r), ?_⟩
  funext b
  apply Subtype.ext
  change r.val⁻¹ * (geometricIntersectionNumber R hg hgenus hGeom (curve r) b : ℝ) =
    Q.q b (r.val⁻¹ • pantsVector (shiftPants (k r) x))
  rw [(Q.cost b).smul _ (inv_pos.mpr r.property).le, hprofile]

end LowDimensionalTopology.Geometry.Teichmuller.PantsSublinearEstimate
