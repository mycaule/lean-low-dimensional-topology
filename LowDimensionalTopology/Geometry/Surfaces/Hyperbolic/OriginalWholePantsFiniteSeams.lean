/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFinitePantsAmbientStars
public import Mathlib.Topology.MetricSpace.Gluing

/-! Actual whole pants with paired equal original full cuff lengths
construct all ambient seam changes, their finite star cover, and actual
local quotient maps. No seam or quotient chart certificate is supplied. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace
open scoped UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius TauCeti.UpperHalfPlane
open OAI.Yamabe.Manifolds OAI.Yamabe.Surgery
section Actual
variable {g : ℕ} (inc : OriginalFNCuffIncidence g)
    {Y : Fin (2 * g - 2) → Type} [∀ a, TopologicalSpace (Y a)]
    (R : ∀ a, RiemannSurface (Y a)) (M : ∀ a, HyperbolicSurfaceModel (R a))
    (U : ∀ a, Set (Y a)) (q : ∀ a, Fin 3 → OriginalClosedGeodesic (M a))
    (htrace : ∀ a i, range (q a i).curve ⊆ closure (U a))
    (hsimple : ∀ a i, Function.Injective ((q a i).periodic.lift : AddCircle (1 : ℝ) → Y a))

/-- From actual original whole pants, actual complete cuff census and
equal full original periods, construct the finite gluing's actual local
quotient charts. Arbitrary real raw collar shifts are retained. -/
theorem exists_original_whole_pants_ambient_stars_with_sectors
    (hg : 2 ≤ g)
    (hP : ∀ a, IsHyperbolicPairOfPants (M a) (U a))
    (hdisc : ∀ a, IsPreconnected ((M a).discCover ⁻¹' U a))
    (hfront : ∀ a i, range (q a i).curve ⊆ frontier (U a))
    (hcensus : ∀ a, frontier (U a) = ⋃ i, range (q a i).curve)
    (hdis : ∀ a, Pairwise (fun i k : Fin 3 => Disjoint (range (q a i).curve) (range (q a k).curve)))
    (hlen : ∀ j : Fin (3 * g - 3),
      (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).length =
        (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).length)
    (shifts : Fin (3 * g - 3) → ℝ) :
    ∃ (G : ∀ j : Fin (3 * g - 3),
      (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).tubularNeighborhood
          (collarHalfWidth (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).length.toReal) ≃ₜ
        (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).tubularNeighborhood
          (collarHalfWidth (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).length.toReal)),
      ∃ (hGtrace : ∀ j, G j '' {x | x.val ∈ range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve} =
      {y | y.val ∈ range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve}),
      ∃ (e : ∀ j : Fin (3 * g - 3),
      OpenPartialHomeomorph (Y (inc.copy (j, 0)).1) (Y (inc.copy (j, 1)).1)),
      ∃ (hes : ∀ j, (e j).source =
      (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).tubularNeighborhood
        (collarHalfWidth (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).length.toReal)),
      ∃ (heG : ∀ j x, e j x.val = (G j x).val),
      (∀ j, RiemannAnalyticMap
        (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).collarAtlas
        (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).collarAtlas (G j)) ∧
      (∀ j, RiemannAnalyticMap (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).collarAtlas
        (R (inc.copy (j, 1)).1).toRiemannAtlas (fun x => e j x.val)) ∧
      (∀ j, RiemannAnalyticMap (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).collarAtlas
        (R (inc.copy (j, 0)).1).toRiemannAtlas (fun y => (e j).symm y.val)) ∧
      (∀ j x, x ∈ range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve →
        ∀ᶠ z in 𝓝 x,
          (z ∈ closure (U (inc.copy (j, 0)).1) ∨ e j z ∈ closure (U (inc.copy (j, 1)).1)) ∧
          (z ∈ closure (U (inc.copy (j, 0)).1) → e j z ∈ closure (U (inc.copy (j, 1)).1) →
            z ∈ range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve)) ∧
      (∀ j y, y ∈ range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve →
        ∀ᶠ w in 𝓝 y,
          (w ∈ closure (U (inc.copy (j, 1)).1) ∨ (e j).symm w ∈ closure (U (inc.copy (j, 0)).1)) ∧
          (w ∈ closure (U (inc.copy (j, 1)).1) → (e j).symm w ∈ closure (U (inc.copy (j, 0)).1) →
            w ∈ range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve)) ∧
      (originalPantsAmbientStarGlue inc R M U q htrace hsimple G hGtrace e hes heG).Full ∧
      (∃ p : (Σ a, Y a) → (originalPantsAmbientStarGlue inc R M U q htrace hsimple G hGtrace e hes heG).M,
        (originalPantsAmbientStarGlue inc R M U q htrace hsimple G hGtrace e hes heG).QuotientConditions p) ∧
      ∀ j, ∃ B C : PSL(2, ℝ),
        (range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve = range (fun u : ℝ =>
          (M (inc.copy (j, 0)).1).halfPlaneCover (B⁻¹ • geodesicLine 1 u))) ∧
        (range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve = range (fun u : ℝ =>
          (M (inc.copy (j, 1)).1).halfPlaneCover (C⁻¹ • geodesicLine 1 u))) ∧
        ∀ x : ℍ, (B • x).re = 0 → ∀ᶠ z in 𝓝 x,
          e j ((M (inc.copy (j, 0)).1).halfPlaneCover z) =
            (M (inc.copy (j, 1)).1).halfPlaneCover ((C⁻¹ * cyclicBoundaryLift (shifts j) * B) • z) := by
  have hh (j : Fin (3 * g - 3)) :=
    (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).exists_whole_pants_ambient_seam
      (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2)
      (U (inc.copy (j, 0)).1) (U (inc.copy (j, 1)).1)
      (hP _) (hP _) (hdisc _) (hdisc _) (hfront _ _) (hfront _ _)
      (hsimple _ _) (hsimple _ _) (hlen j) (shifts j)
  choose G e hGa hGtrace hes het heG hea htile htileInv hSL using hh
  have hfull := originalPantsAmbientStarGlue_full inc R M U q htrace hsimple G hGtrace e hes heG
    hP hdisc hfront hcensus hdis htile htileInv
  let (a : Fin (2 * g - 2)) : MetricSpace (Y a) := (M a).metricSpace
  let (a : Fin (2 * g - 2)) : Nonempty (Y a) := (R a).connectedSpace.toNonempty
  let : MetricSpace (Σ a, Y a) := Metric.Sigma.metricSpace
  let a₀ : Fin (2 * g - 2) := ⟨0, by omega⟩
  have hne : {z : Σ a, Y a | z.2 ∈ closure (U z.1)}.Nonempty :=
    ⟨⟨a₀, (q a₀ 0).curve 0⟩, htrace a₀ 0 (mem_range_self 0)⟩
  obtain ⟨p, hp⟩ := hfull.exists_good hne
  refine ⟨G, hGtrace, e, hes, heG, hGa, hea, ?_, htile, htileInv, hfull, ⟨p, hp⟩, hSL⟩
  intro j
  exact (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).ambient_cuff_change_inverse_analytic
    (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2) (G j) (hGa j) (e j) (hes j) (heG j)

/-- From actual original whole pants, actual complete cuff census and
equal full original periods, construct the finite gluing's actual local
quotient charts. Arbitrary real raw collar shifts are retained. -/
theorem exists_original_whole_pants_ambient_stars
    (hg : 2 ≤ g)
    (hP : ∀ a, IsHyperbolicPairOfPants (M a) (U a))
    (hdisc : ∀ a, IsPreconnected ((M a).discCover ⁻¹' U a))
    (hfront : ∀ a i, range (q a i).curve ⊆ frontier (U a))
    (hcensus : ∀ a, frontier (U a) = ⋃ i, range (q a i).curve)
    (hdis : ∀ a, Pairwise (fun i k : Fin 3 => Disjoint (range (q a i).curve) (range (q a k).curve)))
    (hlen : ∀ j : Fin (3 * g - 3),
      (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).length =
        (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).length)
    (shifts : Fin (3 * g - 3) → ℝ) :
    ∃ (G : ∀ j : Fin (3 * g - 3),
      (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).tubularNeighborhood
          (collarHalfWidth (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).length.toReal) ≃ₜ
        (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).tubularNeighborhood
          (collarHalfWidth (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).length.toReal)),
      ∃ (hGtrace : ∀ j, G j '' {x | x.val ∈ range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve} =
      {y | y.val ∈ range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve}),
      ∃ (e : ∀ j : Fin (3 * g - 3),
      OpenPartialHomeomorph (Y (inc.copy (j, 0)).1) (Y (inc.copy (j, 1)).1)),
      ∃ (hes : ∀ j, (e j).source =
      (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).tubularNeighborhood
        (collarHalfWidth (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).length.toReal)),
      ∃ (heG : ∀ j x, e j x.val = (G j x).val),
      (∀ j, RiemannAnalyticMap
        (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).collarAtlas
        (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).collarAtlas (G j)) ∧
      (∀ j, RiemannAnalyticMap (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).collarAtlas
        (R (inc.copy (j, 1)).1).toRiemannAtlas (fun x => e j x.val)) ∧
      (∀ j, RiemannAnalyticMap (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).collarAtlas
        (R (inc.copy (j, 0)).1).toRiemannAtlas (fun y => (e j).symm y.val)) ∧
      (originalPantsAmbientStarGlue inc R M U q htrace hsimple G hGtrace e hes heG).Full ∧
      (∃ p : (Σ a, Y a) → (originalPantsAmbientStarGlue inc R M U q htrace hsimple G hGtrace e hes heG).M,
        (originalPantsAmbientStarGlue inc R M U q htrace hsimple G hGtrace e hes heG).QuotientConditions p) ∧
      ∀ j, ∃ B C : PSL(2, ℝ),
        (range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve = range (fun u : ℝ =>
          (M (inc.copy (j, 0)).1).halfPlaneCover (B⁻¹ • geodesicLine 1 u))) ∧
        (range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve = range (fun u : ℝ =>
          (M (inc.copy (j, 1)).1).halfPlaneCover (C⁻¹ • geodesicLine 1 u))) ∧
        ∀ x : ℍ, (B • x).re = 0 → ∀ᶠ z in 𝓝 x,
          e j ((M (inc.copy (j, 0)).1).halfPlaneCover z) =
            (M (inc.copy (j, 1)).1).halfPlaneCover ((C⁻¹ * cyclicBoundaryLift (shifts j) * B) • z) := by
  obtain ⟨G, hGtrace, e, hes, heG, hGa, hea, heaInv, _htile, _htileInv,
    hfull, hgood, hSL⟩ :=
    exists_original_whole_pants_ambient_stars_with_sectors inc R M U q htrace hsimple
      hg hP hdisc hfront hcensus hdis hlen shifts
  exact ⟨G, hGtrace, e, hes, heG, hGa, hea, heaInv, hfull, hgood, hSL⟩

end Actual
end LowDimensionalTopology.Geometry.Teichmuller
