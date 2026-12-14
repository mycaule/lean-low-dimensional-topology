/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalWholePantsStrongSeamGerms
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalWholePantsClosedQuotient
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFinitePantsNativeFibers
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuotientAtlasAssembly

/-! The SAME actual closed finite pants quotient, its original ambient
projection, and compatible native half-plane charts are constructed
simultaneously. Every original point over the actual closed cores has an
identity inverse square in the actual target chart family. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace
open scoped UpperHalfPlane Manifold MatrixGroups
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



/-- Actual whole pants construct one closed target together with its
actual original projection, native analytic half-plane chart cover, all
real SL overlaps and original-cover inverse germs over every core point. -/
theorem exists_original_whole_pants_closed_native_quotient_with_seam_germs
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
      (∀ j, OriginalAnalyticSeamGerms
        (R (inc.copy (j, 0)).1) (R (inc.copy (j, 1)).1)
        (U (inc.copy (j, 0)).1) (U (inc.copy (j, 1)).1)
        (range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve)
        (range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve)
        ((q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).boundaryHomeomorphOfCollar
          (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2) (G j) (hGtrace j))) ∧
      ∃ (S : ClosedRiemannSurface (Quotient (originalGeodesicPantsGluingSetoid inc R M U q htrace hsimple hdis
        (fun j => (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).boundaryHomeomorphOfCollar
          (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2) (G j) (hGtrace j)))))
        (P : (Σ a, Y a) → Quotient (originalGeodesicPantsGluingSetoid inc R M U q htrace hsimple hdis
        (fun j => (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).boundaryHomeomorphOfCollar
          (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2) (G j) (hGtrace j)))),
        (∀ x : Σ a, closure (U a), P ⟨x.1, x.2.val⟩ = Quotient.mk _ x) ∧
        ∃ (ι : Type) (T : ι → OpenPartialHomeomorph
          (Quotient (originalGeodesicPantsGluingSetoid inc R M U q htrace hsimple hdis
        (fun j => (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).boundaryHomeomorphOfCollar
          (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2) (G j) (hGtrace j)))) ℍ),
          (∀ y, ∃ i, y ∈ (T i).source) ∧
          (∀ i (b : OriginalComplexChart S.toRiemannSurface),
            AnalyticOnNhd ℂ (fun z => (T i (b.val.symm z) : ℂ)) (b.val.symm.trans (T i)).source) ∧
          (∀ i j y, y ∈ (T i).source → y ∈ (T j).source →
            ∃ A : SL(2, ℝ), (T j : _ → ℍ) =ᶠ[𝓝 y] (fun w => A • T i w)) ∧
          ∀ a (z : ℍ), (M a).halfPlaneCover z ∈ closure (U a) →
            ∃ j, P ⟨a, (M a).halfPlaneCover z⟩ ∈ (T j).source ∧
              (fun w : ℍ => T j (P ⟨a, (M a).halfPlaneCover w⟩)) =ᶠ[𝓝 z] id := by
  let (a : Fin (2 * g - 2)) : Nonempty (Y a) := (R a).connectedSpace.toNonempty
  let (a : Fin (2 * g - 2)) : T2Space (Y a) := (R a).t2Space
  obtain ⟨G, hGtrace, e, hes, heG, _hGa, hea, heaInv, htile, _htileInv,
    _hfull, ⟨p, hp⟩, hSL⟩ :=
    exists_original_whole_pants_ambient_stars_with_sectors inc R M U q htrace hsimple
      hg hP hdisc hfront hcensus hdis hlen shifts
  have het := originalPantsAmbientSeamChange_target_eq (inc := inc) (R := R) (M := M)
    (q := q) (G := G) (e := e) (hes := hes) (heG := heG)
  have hface := originalPantsAmbientStarGlue_analytic_faces inc R M U q htrace hsimple G hGtrace e hes heG
    het hea heaInv
  have hmatrix (j : Fin (3 * g - 3)) : ∃ B K : PSL(2, ℝ),
      (range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve = range (fun u : ℝ =>
        (M (inc.copy (j, 0)).1).halfPlaneCover (B⁻¹ • geodesicLine 1 u))) ∧
      ∀ x : ℍ, (B • x).re = 0 → ∀ᶠ z in 𝓝 x,
        e j ((M (inc.copy (j, 0)).1).halfPlaneCover z) =
          (M (inc.copy (j, 1)).1).halfPlaneCover (K • z) := by
    obtain ⟨B, C, hb, _hc, hs⟩ := hSL j
    exact ⟨B, C⁻¹ * cyclicBoundaryLift (shifts j) * B, hb, hs⟩
  have hnative := originalPantsAmbientStarGlue_nativeFiberGerms inc R M U q htrace hsimple G hGtrace e hes heG
    p hp hmatrix
  let H := fun j => (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).boundaryHomeomorphOfCollar
    (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2) (G j) (hGtrace j)
  let Q := Quotient (originalGeodesicPantsGluingSetoid inc R M U q htrace hsimple hdis H)
  obtain ⟨hco, ht2⟩ := originalGeodesicPantsGluing_compact_t2 inc R M U q htrace hsimple hdis H hcompact
  let : CompactSpace Q := hco
  let : T2Space Q := ht2
  let : ConnectedSpace Q := D.originalGeodesicPantsGluing_connected R M U q hP htrace hsimple hdis H
  let Γ := originalPantsAmbientStarGlue inc R M U q htrace hsimple G hGtrace e hes heG
  let E := originalPantsAmbientStarGlue_quotientHomeomorph inc R M U q htrace hsimple G hGtrace e hes heG hdis
  obtain ⟨S, ι, T, hcover, han, hov, hinv⟩ :=
    exists_closed_native_star_quotient_atlas R M Γ p hp hface hnative E
  let P : (Σ a, Y a) → Q := E ∘ p
  have hcore (x : Σ a, closure (U a)) : P ⟨x.1, x.2.val⟩ = Quotient.mk _ x := by
    change E (p (sigmaCoreAmbientHomeomorph (fun a => closure (U a)) x).val) = _
    rw [hp.eq_proj (sigmaCoreAmbientHomeomorph (fun a => closure (U a)) x).property]
    change Quotient.mk _ ((sigmaCoreAmbientHomeomorph (fun a => closure (U a))).symm
      (sigmaCoreAmbientHomeomorph (fun a => closure (U a)) x)) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  refine ⟨G, hGtrace, ?_, S, P, hcore, ι, T, hcover, han, hov, hinv⟩
  intro j
  exact originalAnalyticSeamGerms_of_whole_pants_seam
    (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2)
    (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2)
    (U (inc.copy (j, 0)).1) (U (inc.copy (j, 1)).1)
    (hP _) (hP _) (hdisc _) (hdisc _) (hfront _ _)
    (G j) (hGtrace j) (e j) (hes j) (heG j) (hea j) (htile j)

/-- Actual whole pants construct one closed target together with its
actual original projection, native analytic half-plane chart cover, all
real SL overlaps and original-cover inverse germs over every core point. -/
theorem exists_original_whole_pants_closed_native_quotient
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
      ∃ (S : ClosedRiemannSurface (Quotient (originalGeodesicPantsGluingSetoid inc R M U q htrace hsimple hdis
        (fun j => (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).boundaryHomeomorphOfCollar
          (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2) (G j) (hGtrace j)))))
        (P : (Σ a, Y a) → Quotient (originalGeodesicPantsGluingSetoid inc R M U q htrace hsimple hdis
        (fun j => (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).boundaryHomeomorphOfCollar
          (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2) (G j) (hGtrace j)))),
        (∀ x : Σ a, closure (U a), P ⟨x.1, x.2.val⟩ = Quotient.mk _ x) ∧
        ∃ (ι : Type) (T : ι → OpenPartialHomeomorph
          (Quotient (originalGeodesicPantsGluingSetoid inc R M U q htrace hsimple hdis
        (fun j => (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).boundaryHomeomorphOfCollar
          (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2) (G j) (hGtrace j)))) ℍ),
          (∀ y, ∃ i, y ∈ (T i).source) ∧
          (∀ i (b : OriginalComplexChart S.toRiemannSurface),
            AnalyticOnNhd ℂ (fun z => (T i (b.val.symm z) : ℂ)) (b.val.symm.trans (T i)).source) ∧
          (∀ i j y, y ∈ (T i).source → y ∈ (T j).source →
            ∃ A : SL(2, ℝ), (T j : _ → ℍ) =ᶠ[𝓝 y] (fun w => A • T i w)) ∧
          ∀ a (z : ℍ), (M a).halfPlaneCover z ∈ closure (U a) →
            ∃ j, P ⟨a, (M a).halfPlaneCover z⟩ ∈ (T j).source ∧
              (fun w : ℍ => T j (P ⟨a, (M a).halfPlaneCover w⟩)) =ᶠ[𝓝 z] id := by
  obtain ⟨G, hGtrace, _hseams, S, P, hcore, ι, T, hcover, han, hov, hinv⟩ :=
    exists_original_whole_pants_closed_native_quotient_with_seam_germs
      inc R M U q htrace hsimple D hg hP hdisc hfront hcensus hdis hlen shifts hcompact
  exact ⟨G, hGtrace, S, P, hcore, ι, T, hcover, han, hov, hinv⟩

end Actual
end LowDimensionalTopology.Geometry.Teichmuller
