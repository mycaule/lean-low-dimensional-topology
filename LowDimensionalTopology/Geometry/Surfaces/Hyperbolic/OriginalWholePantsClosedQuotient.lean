/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFinitePantsAnalyticQuotient
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFinitePantsAnalyticFaces
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPantsQuotientConnected

/-! Actual closed Riemann surfaces obtained by gluing the literal
original whole pants cores along the original equal-length cuffs.
The actual target atlas and its pants-interior analytic maps are products
of the construction, not inputs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic
section Actual
variable {g : ℕ} (inc : OriginalFNCuffIncidence g)
    {Y : Fin (2 * g - 2) → Type} [∀ a, TopologicalSpace (Y a)]
    (R : ∀ a, RiemannSurface (Y a)) (M : ∀ a, HyperbolicSurfaceModel (R a))
    (U : ∀ a, Set (Y a)) (q : ∀ a, Fin 3 → OriginalClosedGeodesic (M a))
    (htrace : ∀ a i, range (q a i).curve ⊆ closure (U a))
    (hsimple : ∀ a i, Function.Injective ((q a i).periodic.lift : AddCircle (1 : ℝ) → Y a))


/-- The compatible analytic atlas on the SAME literal finite quotient
is constructed from the actual equal-length whole pants. -/
theorem exists_original_whole_pants_finite_analytic_atlas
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
      ∃ B : RiemannAtlas (Quotient (originalGeodesicPantsGluingSetoid inc R M U q htrace hsimple hdis
        (fun j => (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).boundaryHomeomorphOfCollar
          (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2) (G j) (hGtrace j)))),
      ∀ a, RiemannAnalyticMap
        ((R a).toRiemannAtlas.liftLocalHomeomorph (Subtype.val : U a → Y a)
          (hP a).1.isOpenEmbedding_subtypeVal.isLocalHomeomorph) B
        (fun x : U a => Quotient.mk _ ⟨a, ⟨x.val, subset_closure x.property⟩⟩) := by
  let (a : Fin (2 * g - 2)) : Nonempty (Y a) := (R a).connectedSpace.toNonempty
  obtain ⟨G, hGtrace, e, hes, heG, _hGa, hea, heaInv, _hfull, ⟨p, hp⟩, _hSL⟩ :=
    exists_original_whole_pants_ambient_stars inc R M U q htrace hsimple
      hg hP hdisc hfront hcensus hdis hlen shifts
  have het := originalPantsAmbientSeamChange_target_eq (inc := inc) (R := R) (M := M)
    (q := q) (G := G) (e := e) (hes := hes) (heG := heG)
  have hface := originalPantsAmbientStarGlue_analytic_faces inc R M U q htrace hsimple G hGtrace e hes heG
    het hea heaInv
  obtain ⟨B, hBa⟩ := originalPantsAmbientStarGlue_analytic_quotient inc R M U q htrace hsimple G hGtrace e hes heG
    (fun a => (hP a).1) hdis p hp hface
  exact ⟨G, hGtrace, B, hBa⟩

/-- The actual literal gluing is a genuine closed Riemann surface, with
analytic original pants interiors. Connectedness follows from the same
reference incidence; compactness and separation follow from the finite
actual closed cores. -/
theorem exists_original_whole_pants_closed_riemann_quotient
    {X₀ : Type} [TopologicalSpace X₀] {R₀ : ClosedRiemannSurface X₀}
    {M₀ : HyperbolicSurfaceModel R₀.toRiemannSurface}
    (D : OriginalFNRealization M₀ inc)
    (hg : 2 ≤ g)
    (hP : ∀ a, IsHyperbolicPairOfPants (M a) (U a))
    (hdisc : ∀ a, IsPreconnected ((M a).discCover ⁻¹' U a))
    (hfront : ∀ a i, range (q a i).curve ⊆ frontier (U a))
    (hcensus : ∀ a, frontier (U a) = ⋃ i, range (q a i).curve)
    (hdis : ∀ a, Pairwise (fun i k : Fin 3 => Disjoint (range (q a i).curve) (range (q a k).curve)))
    (hlen : ∀ j : Fin (3 * g - 3),
      (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).length =
        (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).length)
    (shifts : Fin (3 * g - 3) → ℝ)
    (hcompact : ∀ a, IsCompact (closure (U a))) :
    ∃ (G : ∀ j : Fin (3 * g - 3),
      (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).tubularNeighborhood
          (collarHalfWidth (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).length.toReal) ≃ₜ
        (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).tubularNeighborhood
          (collarHalfWidth (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).length.toReal)),
      ∃ (hGtrace : ∀ j, G j '' {x | x.val ∈ range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve} =
      {y | y.val ∈ range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve}),
      ∃ S : ClosedRiemannSurface (Quotient (originalGeodesicPantsGluingSetoid inc R M U q htrace hsimple hdis
        (fun j => (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).boundaryHomeomorphOfCollar
          (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2) (G j) (hGtrace j)))),
      ∀ a, RiemannAnalyticMap
        ((R a).toRiemannAtlas.liftLocalHomeomorph (Subtype.val : U a → Y a)
          (hP a).1.isOpenEmbedding_subtypeVal.isLocalHomeomorph) S.toRiemannSurface.toRiemannAtlas
        (fun x : U a => Quotient.mk _ ⟨a, ⟨x.val, subset_closure x.property⟩⟩) := by
  obtain ⟨G, hGtrace, B, hBa⟩ := exists_original_whole_pants_finite_analytic_atlas inc R M U q htrace hsimple
    hg hP hdisc hfront hcensus hdis hlen shifts
  let H := fun j => (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).boundaryHomeomorphOfCollar
    (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2) (G j) (hGtrace j)
  obtain ⟨hco, ht2⟩ := originalGeodesicPantsGluing_compact_t2 inc R M U q htrace hsimple hdis H hcompact
  have hconn := D.originalGeodesicPantsGluing_connected R M U q hP htrace hsimple hdis H
  let S : ClosedRiemannSurface (Quotient
      (originalGeodesicPantsGluingSetoid inc R M U q htrace hsimple hdis H)) :=
    { toRiemannSurface := { toRiemannAtlas := B, t2Space := ht2, connectedSpace := hconn }
      compactSpace := hco }
  exact ⟨G, hGtrace, S, hBa⟩

end Actual
end LowDimensionalTopology.Geometry.Teichmuller
