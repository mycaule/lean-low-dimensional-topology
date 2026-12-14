/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNQuotientCuffImages
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffChartIsometricImage

/-! The literal finite pants quotient's raw hyperbolic chart squares
produce its complete simple disjoint geodesic cuff family, retaining every
source cuff clock and full length. Genus and a marking are not inferred. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

variable {g : ℕ} (inc : OriginalFNCuffIncidence g)
    {Y : Fin (2 * g - 2) → Type} [∀ a, TopologicalSpace (Y a)]
    (R : ∀ a, RiemannSurface (Y a)) (M : ∀ a, HyperbolicSurfaceModel (R a))
    (U : ∀ a, Set (Y a)) (q : ∀ a, Fin 3 → OriginalClosedGeodesic (M a))
    (htrace : ∀ a i, range (q a i).curve ⊆ closure (U a))
    (hsimple : ∀ a i, Function.Injective ((q a i).periodic.lift : AddCircle (1 : ℝ) → Y a))
    (hdis : ∀ a, Pairwise (fun i k : Fin 3 => Disjoint (range (q a i).curve) (range (q a k).curve)))
    (H : ∀ j : Fin (3 * g - 3),
      range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve ≃ₜ
        range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve)

local notation "Q" => Quotient (originalGeodesicPantsGluingSetoid inc R M U q htrace hsimple hdis H)
local notation "F" => originalGeodesicPantsQuotientCuff inc R M U q htrace hsimple hdis H

/-- Once the actual quotient carries compatible raw hyperbolic charts,
their original cuff squares yield all simple disjoint target cuffs at
once, with the original full clocks, every BV prefix and all full lengths.
No preselected target geodesic family, metric comparison or marking enters. -/
theorem exists_originalGeodesicPantsQuotient_cuff_family
    (S : ClosedRiemannSurface Q) (N : HyperbolicSurfaceModel S.toRiemannSurface)
    {ι : Type*} (T : ι → OpenPartialHomeomorph Q ℍ)
    (hcover : ∀ y, ∃ i, y ∈ (T i).source)
    (ha : ∀ i (e : OriginalComplexChart S.toRiemannSurface),
      AnalyticOnNhd ℂ (fun z => (T i (e.val.symm z) : ℂ)) (e.val.symm.trans (T i)).source)
    (hSL : ∀ i k y, y ∈ (T i).source → y ∈ (T k).source →
      ∃ A : SL(2, ℝ), (T k : Q → ℍ) =ᶠ[𝓝 y] fun w => A • T i w)
    (L : Fin (3 * g - 3) → HalfPlaneLine)
    (haxis : ∀ j, range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve =
      (M (inc.copy (j, 0)).1).halfPlaneCover '' (L j).carrier)
    (hraw : ∀ j (z : (L j).carrier), ∃ (i : ι) (B : SL(2, ℝ)),
      originalCuffLiftTraceMap (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2) (L j) (haxis j) (F j) z ∈ (T i).source ∧
      (fun w : (L j).carrier => T i (originalCuffLiftTraceMap
        (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2) (L j) (haxis j) (F j) w))
        =ᶠ[𝓝 z] fun w => B • w.val) :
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
  have hex (j : Fin (3 * g - 3)) :=
    (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).exists_simple_image_of_closed_hyperbolic_atlas
      (hsimple _ _) (L j) (haxis j)
      (F j) (originalGeodesicPantsQuotientCuff_injective inc R M U q htrace hsimple hdis H j)
      S N T hcover ha hSL (hraw j)
  choose c hc hs hr hp hl using hex
  have hpair : Pairwise (fun j k => Disjoint (range (c j).curve) (range (c k).curve)) := by
    intro j k hjk
    rw [hr, hr]
    exact originalGeodesicPantsQuotientCuff_pairwise_disjoint inc R M U q htrace hsimple hdis H hjk
  have hinj : Function.Injective (fun j => range (c j).curve) := by
    intro j k he
    change range (c j).curve = range (c k).curve at he
    by_contra hjk
    have hmem : (c j).curve 0 ∈ range (c k).curve := by
      rw [← he]
      exact mem_range_self 0
    exact disjoint_left.mp (hpair hjk) (mem_range_self 0) hmem
  refine ⟨c, hc, hs, hr, hp, hl, hinj, ?_, ?_⟩
  · rintro C ⟨j, rfl⟩
    exact ⟨c j, hs j, rfl⟩
  · rintro C ⟨j, rfl⟩ D ⟨k, rfl⟩ hne
    exact hpair (fun hjk => hne (congrArg (fun i => range (c i).curve) hjk))

end LowDimensionalTopology.Geometry.Teichmuller
