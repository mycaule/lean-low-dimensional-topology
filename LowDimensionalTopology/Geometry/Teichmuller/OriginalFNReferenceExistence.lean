/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.PaperLibStandardPantsType
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMaximalCutAssembly
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedRealizationExistence
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsNoInteriorGeodesic

/-! Existence of the initial original FN realization. The actual standard
family is straightened on the given original closed surface. Its entire
complement has the actual pants type, which proves maximality. The genuine
two-copy incidence, own-kernel cuffs, projection homeomorphisms and shortest
orthogonal seams are then constructed. No reference FN data are assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation
open TauCeti.UpperHalfPlane

/-- Any complete indexed original pants cut produces an original FN
realization. Maximality, both actual cuff copies and every shortest seam
are conclusions derived from the actual pieces. -/
theorem exists_original_fn_realization_of_pants
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    (M : HyperbolicSurfaceModel R.toRiemannSurface) {g : ℕ}
    (global : Fin (3 * g - 3) → OriginalClosedGeodesic M)
    (hsimple : ∀ j, Function.Injective ((global j).periodic.lift : AddCircle (1 : ℝ) → X))
    (hdistinct : Function.Injective (fun j => range (global j).curve))
    (hfamily : IsSimpleGeodesicFamily M (range (fun j => range (global j).curve)))
    (component : Fin (2 * g - 2) ≃
      {C : Set X // C ∈ geodesicComplementComponents (range (fun j => range (global j).curve))})
    (hpants : ∀ C ∈ geodesicComplementComponents (range (fun j => range (global j).curve)),
      IsHyperbolicPairOfPants M C) :
    ∃ (inc : OriginalFNCuffIncidence g) (D : OriginalFNRealization M inc),
      D.cuff = global ∧ ∀ a, (D.component a).val = (component a).val := by
  apply exists_original_fn_realization_of_pants_and_no_simple_interior M global hsimple hdistinct
    hfamily component hpants
  intro C hC q hq
  exact IsHyperbolicPairOfPants.not_simple_closed_geodesic_subset M C (hpants C hC) q hq

/-- On any original closed genus-`g` model, construct a complete actual
standard FN reference. The actual cuff matching, ALL component matching,
and exact `2g - 2` census are retained. No initial reference realization,
signature, area, pants, intrinsic-copy or seam premise is supplied. -/
theorem exists_original_fn_standard_reference
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) :
    ∃ (inc : OriginalFNCuffIncidence g) (D : OriginalFNRealization M inc)
      (f : HyperbolicSurface hg ≃ₜ X),
      (∀ j, f '' range (paperLibStandardPantsCircle hg j).val = range (D.cuff j).curve) ∧
      (∀ a, (D.component a).val = f '' (paperLibStandardPantsComponentEquiv hg a).val) ∧
      (geodesicComplementComponents (range (fun j => range (D.cuff j).curve))).ncard = 2 * g - 2 := by
  obtain ⟨global, f, component, hsimple, hdistinct, hfamily, hcuff, hcomponent, hpants, hcount⟩ :=
    exists_original_standard_pants_decomposition_geometry hg R hgenus M
  obtain ⟨inc, D, hglobal, hDcomponent⟩ := exists_original_fn_realization_of_pants M global hsimple
    hdistinct hfamily component hpants
  refine ⟨inc, D, f, ?_, ?_, ?_⟩
  · rw [hglobal]
    exact hcuff
  · exact fun a => (hDcomponent a).trans (hcomponent a)
  · rw [hglobal]
    exact hcount

/-- Initial original FN realizations exist on every actual original
closed hyperbolic model in genus at least two. -/
theorem exists_original_fn_realization
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) :
    ∃ inc : OriginalFNCuffIncidence g, Nonempty (OriginalFNRealization M inc) := by
  obtain ⟨inc, D, _f, _hcuff, _hcomponent, _hcount⟩ :=
    exists_original_fn_standard_reference R hg hgenus M
  exact ⟨inc, ⟨D⟩⟩

/-- The initial reference and its complete actual marked target family
both exist, with the original canonical-model assumptions only. -/
theorem exists_original_fn_reference_and_geometric_family
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) {e : X ≃ₜ PolygonQuotient g}
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m)) :
    ∃ (inc : OriginalFNCuffIncidence g) (D : OriginalFNRealization M inc),
      Nonempty (OriginalFNGeometricFamily hA D) := by
  obtain ⟨inc, ⟨D⟩⟩ := exists_original_fn_realization R hg hgenus M
  exact ⟨inc, D, D.nonempty_geometricFamily hg hgenus hA⟩

end LowDimensionalTopology.Geometry.Teichmuller
