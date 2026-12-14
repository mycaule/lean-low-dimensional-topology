/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNQuotientGeodesicFamily
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNQuotientPantsCensus
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicLength
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicTraceUniqueness

/-! Literal ambient inverse chart squares produce all actual target
cuffs with their original clocks and full lengths. Every original source
axis and every required restricted chart square are constructed internally. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius

private theorem exists_actual_projected_cuff_axis
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (q : OriginalClosedGeodesic M) :
    ∃ L : HalfPlaneLine, range q.curve = M.halfPlaneCover '' L.carrier := by
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hA, ht⟩ := q.exists_actual_hyperbolic_cover hp
  exact ⟨hHyperbolicAxis A hA ht, q.trace_eq_axis_image_of_covers hp A hAΓ hA ht hcov⟩

variable {g : ℕ} (inc : OriginalFNCuffIncidence g)
    {Y : Fin (2 * g - 2) → Type} [∀ a, TopologicalSpace (Y a)]
    (R : ∀ a, RiemannSurface (Y a)) (M : ∀ a, HyperbolicSurfaceModel (R a))
    (U : ∀ a, Set (Y a)) (q : ∀ a, Fin 3 → OriginalClosedGeodesic (M a))
    (ht : ∀ a i, range (q a i).curve ⊆ closure (U a))
    (hs : ∀ a i, Function.Injective ((q a i).periodic.lift : AddCircle (1 : ℝ) → Y a))
    (hd : ∀ a, Pairwise (fun i k : Fin 3 => Disjoint (range (q a i).curve) (range (q a k).curve)))
    (H : ∀ j : Fin (3 * g - 3),
      range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve ≃ₜ
        range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve)

local notation "Q" => Quotient (originalGeodesicPantsGluingSetoid inc R M U q ht hs hd H)
local notation "F" => originalGeodesicPantsQuotientCuff inc R M U q ht hs hd H

/-- Actual ambient inverse-chart squares construct the complete target
simple geodesic cuff family, retaining the original real clocks, every BV
prefix and all full lengths. No target cuff, axis or global SL map is input. -/
theorem exists_originalGeodesicPantsQuotient_cuffs_of_inverse_charts
    (S : ClosedRiemannSurface Q) (N : HyperbolicSurfaceModel S.toRiemannSurface)
    {ι : Type*} (T : ι → OpenPartialHomeomorph Q ℍ)
    (hcover : ∀ y, ∃ i, y ∈ (T i).source)
    (ha : ∀ i (e : OriginalComplexChart S.toRiemannSurface),
      AnalyticOnNhd ℂ (fun z => (T i (e.val.symm z) : ℂ)) (e.val.symm.trans (T i)).source)
    (hSL : ∀ i k y, y ∈ (T i).source → y ∈ (T k).source →
      ∃ A : SL(2, ℝ), (T k : Q → ℍ) =ᶠ[𝓝 y] fun w => A • T i w)
    (P : (Σ a, Y a) → Q)
    (hP : ∀ z : Σ a, closure (U a), P ⟨z.1, z.2.val⟩ = Quotient.mk _ z)
    (hInv : ∀ a (z : ℍ), (M a).halfPlaneCover z ∈ closure (U a) →
      ∃ i, P ⟨a, (M a).halfPlaneCover z⟩ ∈ (T i).source ∧
        (fun w : ℍ => T i (P ⟨a, (M a).halfPlaneCover w⟩)) =ᶠ[𝓝 z] id) :
    ∃ c : Fin (3 * g - 3) → OriginalClosedGeodesic N,
      (∀ j t, (c j).curve t = originalCuffTraceCurve (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2) (F j) t) ∧
      (∀ j, Function.Injective ((c j).periodic.lift : AddCircle (1 : ℝ) → Q)) ∧
      (∀ j, range (c j).curve = range (F j)) ∧
      (∀ j (r : I), N.rectifiableCurveLength (originalCuffPrefixPiece (c j) r) =
        (M (inc.copy (j, 0)).1).rectifiableCurveLength
          (originalCuffPrefixPiece (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2) r)) ∧
      (∀ j, (c j).length = (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).length) ∧
      Function.Injective (fun j => range (c j).curve) ∧
      IsSimpleGeodesicFamily N (range (fun j => range (c j).curve)) := by
  classical
  have hex (j : Fin (3 * g - 3)) := exists_actual_projected_cuff_axis
    (M (inc.copy (j, 0)).1) (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2)
  choose L haxis using hex
  apply exists_originalGeodesicPantsQuotient_cuff_family inc R M U q ht hs hd H
    S N T hcover ha hSL L haxis
  intro j z
  have htrace (w : (L j).carrier) :
      (M (inc.copy (j, 0)).1).halfPlaneCover w ∈ range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve :=
    (Set.ext_iff.mp (haxis j) _).mpr ⟨w.val, w.property, rfl⟩
  have hα (w : (L j).carrier) : originalCuffLiftTraceMap
      (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2) (L j) (haxis j) (F j) w =
        P ⟨(inc.copy (j, 0)).1, (M (inc.copy (j, 0)).1).halfPlaneCover w⟩ := by
    exact (hP ⟨(inc.copy (j, 0)).1, ⟨_, ht _ _ (htrace w)⟩⟩).symm
  obtain ⟨i, hi, hinv⟩ := hInv (inc.copy (j, 0)).1 z.val (ht _ _ (htrace z))
  refine ⟨i, 1, ?_, ?_⟩
  · rw [hα]
    exact hi
  · filter_upwards [continuous_subtype_val.continuousAt.eventually hinv] with w hw
    rw [hα]
    simpa only [id_eq, one_smul] using hw

/-- The SAME inverse squares and the complete original pants census also
produce the entire actual target decomposition and original piece indexing. -/
theorem exists_originalGeodesicPantsQuotient_decomposition_of_inverse_charts
    (hPants : ∀ a, IsHyperbolicPairOfPants (M a) (U a))
    (hcensus : ∀ a, range (fun i => range (q a i).curve) =
      {T | ∃ z ∈ frontier (U a), connectedComponentIn (frontier (U a)) z = T})
    (S : ClosedRiemannSurface Q) (N : HyperbolicSurfaceModel S.toRiemannSurface)
    {ι : Type*} (T : ι → OpenPartialHomeomorph Q ℍ)
    (hcover : ∀ y, ∃ i, y ∈ (T i).source)
    (ha : ∀ i (e : OriginalComplexChart S.toRiemannSurface),
      AnalyticOnNhd ℂ (fun z => (T i (e.val.symm z) : ℂ)) (e.val.symm.trans (T i)).source)
    (hSL : ∀ i k y, y ∈ (T i).source → y ∈ (T k).source →
      ∃ A : SL(2, ℝ), (T k : Q → ℍ) =ᶠ[𝓝 y] fun w => A • T i w)
    (P : (Σ a, Y a) → Q)
    (hP : ∀ z : Σ a, closure (U a), P ⟨z.1, z.2.val⟩ = Quotient.mk _ z)
    (hInv : ∀ a (z : ℍ), (M a).halfPlaneCover z ∈ closure (U a) →
      ∃ i, P ⟨a, (M a).halfPlaneCover z⟩ ∈ (T i).source ∧
        (fun w : ℍ => T i (P ⟨a, (M a).halfPlaneCover w⟩)) =ᶠ[𝓝 z] id) :
    ∃ c : Fin (3 * g - 3) → OriginalClosedGeodesic N,
      (∀ j t, (c j).curve t = originalCuffTraceCurve (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2) (F j) t) ∧
      (∀ j, Function.Injective ((c j).periodic.lift : AddCircle (1 : ℝ) → Q)) ∧
      (∀ j, range (c j).curve = range (F j)) ∧
      (∀ j (r : I), N.rectifiableCurveLength (originalCuffPrefixPiece (c j) r) =
        (M (inc.copy (j, 0)).1).rectifiableCurveLength
          (originalCuffPrefixPiece (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2) r)) ∧
      (∀ j, (c j).length = (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).length) ∧
      Function.Injective (fun j => range (c j).curve) ∧
      IsSimpleGeodesicFamily N (range (fun j => range (c j).curve)) ∧
      ∃ e : Fin (2 * g - 2) ≃
        {C : Set Q // C ∈ geodesicComplementComponents (range (fun j => range (c j).curve))},
        (∀ a, (e a).val = range (originalGeodesicPantsQuotientOpenPiece inc R M U q ht hs hd H a)) ∧
        (∀ C ∈ geodesicComplementComponents (range (fun j => range (c j).curve)),
          IsHyperbolicPairOfPants N C) ∧
        IsGeodesicDecomposingSystem N (range (fun j => range (c j).curve)) := by
  obtain ⟨c, hclock, hsimple, htrace, hprefix, hlength, hdistinct, hfamily⟩ :=
    exists_originalGeodesicPantsQuotient_cuffs_of_inverse_charts inc R M U q ht hs hd H
      S N T hcover ha hSL P hP hInv
  obtain ⟨e, he, hpieces, hmax⟩ := exists_originalGeodesicPantsQuotient_decomposition
    inc R M U q ht hs hd H hPants hcensus S N c hsimple htrace
  exact ⟨c, hclock, hsimple, htrace, hprefix, hlength, hdistinct, hfamily, e, he, hpieces, hmax⟩

end LowDimensionalTopology.Geometry.Teichmuller
