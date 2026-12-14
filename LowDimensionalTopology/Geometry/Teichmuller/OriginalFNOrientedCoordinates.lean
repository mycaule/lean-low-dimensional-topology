/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFullCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalOrientedFrickeCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNReferenceExistence

/-! The native marked space with its QC distance has the full real
length–angle coordinates. A positive canonical cut supplies the
Fricke models and axis alternation, with no assumption on the FN inverse. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) {p : X}
    (cut : OriginalOrientedCanonicalCut R g (lt_trans Nat.zero_lt_one hg) p)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}

local notation "hA" => canonicalNormalizedModelsAvailable_of_originalOrientedCut hg cut
local notation "hAlt" =>
  (fun m => NormalizedCanonicalFuchsianModel.canonicalLastPairAxisAlternation (chosenCanonicalModel (hA) m))

/-- Choose the principal twist arguments at any one base point, then keep
the continuous real lifts on the entire space. The coordinate identities
hold for every actual marked realization, including self-glued pants. -/
theorem exists_originalFNHomeomorphism_of_originalOrientedCut
    (D₀ : OriginalFNRealization M inc) (t₀ : nativeFrickeImage (hA)) :
    let : TopologicalSpace (TeichmullerSpace.{0, 0} R) :=
      (TeichmullerSpace.qcMetricSpace R hg hgenus).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    ∃ (φ : C(nativeFrickeImage (hA), Fin (3 * g - 3) → Circle))
      (Θ : C(nativeFrickeImage (hA), Fin (3 * g - 3) → ℝ)),
      let F := originalFNRealCoordinateMap R hg hgenus (hA) (hAlt) D₀ Θ
      (∀ j, Θ t₀ j = Complex.arg (φ t₀ j)) ∧
      (∀ j, Circle.exp ∘ (fun x => Θ x j) = fun x => φ x j) ∧
      IsHomeomorph F ∧
      IsHomeomorph (F ∘ Set.rangeFactorization (finiteFrickeCoordinates (hA))) ∧
      AnalyticOnNhd ℝ (originalFNRealCoordinateZeroExtension R hg hgenus (hA) (hAlt) D₀ Θ)
        (nativeFrickeImage (hA)) ∧
      ∀ (m : MarkedRiemannSurface.{0, 0} R)
        (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
        (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
        (j : Fin (3 * g - 3)),
        let x := Set.rangeFactorization (finiteFrickeCoordinates (hA)) (TeichmullerSpace.mk m)
        ((F x).1 j : ℝ) = (D.cuff j).length.toReal ∧ φ x j = D.phase j := by
  let : TopologicalSpace (TeichmullerSpace.{0, 0} R) :=
    (TeichmullerSpace.qcMetricSpace R hg hgenus).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  obtain ⟨φ, Θ, hzero, hΘ, ha, he⟩ := exists_originalFNAnalyticRealCoordinates_from_reference
    R hg hgenus (hA) (hAlt) D₀ t₀
  have hφ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (u : OriginalFNMarkedTransport D₀ m D)
      (j : Fin (3 * g - 3)) :
      φ (Set.rangeFactorization (finiteFrickeCoordinates (hA)) (TeichmullerSpace.mk m)) j =
        D.phase j :=
    (congrFun (hΘ j) _).symm.trans (he m N D u j).2
  have hF := originalFNRealCoordinateMap_isHomeomorph_proved R hg hgenus (hA) (hAlt)
    D₀ φ Θ hφ hΘ
  have h₀ := finiteFrickeCoordinates_openEmbedding_of_originalOrientedCut R hg cut hgenus
  refine ⟨φ, Θ, hzero, hΘ, hF, hF.comp h₀.isEmbedding.toHomeomorph.isHomeomorph, ha, ?_⟩
  intro m N D u j
  exact ⟨(he m N D u j).1, hφ m N D u j⟩

/-- Existence on the original closed surface, including the choice of a
genuine geodesic pants reference and its marked incidence. -/
theorem exists_originalFNCoordinates_of_originalOrientedCut
    (M : HyperbolicSurfaceModel R.toRiemannSurface) :
    let : TopologicalSpace (TeichmullerSpace.{0, 0} R) :=
      (TeichmullerSpace.qcMetricSpace R hg hgenus).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    ∃ (inc : OriginalFNCuffIncidence g) (D₀ : OriginalFNRealization M inc)
      (Θ : C(nativeFrickeImage (hA), Fin (3 * g - 3) → ℝ)),
      IsHomeomorph (originalFNRealCoordinateMap R hg hgenus (hA) (hAlt) D₀ Θ ∘
        Set.rangeFactorization (finiteFrickeCoordinates (hA))) ∧
      ∀ (m : MarkedRiemannSurface.{0, 0} R)
        (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
        (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
        (j : Fin (3 * g - 3)),
        Circle.exp (Θ (Set.rangeFactorization (finiteFrickeCoordinates (hA))
          (TeichmullerSpace.mk m)) j) = D.phase j := by
  let : TopologicalSpace (TeichmullerSpace.{0, 0} R) :=
    (TeichmullerSpace.qcMetricSpace R hg hgenus).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  obtain ⟨inc, ⟨D₀⟩⟩ := exists_original_fn_realization R hg hgenus M
  obtain ⟨φ, Θ, _, hΘ, _, h, _, he⟩ :=
    exists_originalFNHomeomorphism_of_originalOrientedCut R hg hgenus cut D₀
      (Set.rangeFactorization (finiteFrickeCoordinates (hA)) (TeichmullerSpace.basePoint R))
  refine ⟨inc, D₀, Θ, h, ?_⟩
  intro m N D t j
  exact (congrFun (hΘ j) _).trans (he m N D t j).2

end LowDimensionalTopology.Geometry.Teichmuller
