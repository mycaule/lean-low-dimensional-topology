/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalWholePantsSectorGluing
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalAnnularPantsBoundaryGerms

/-! Actual annular pants of arbitrary positive cuff lengths have genuine
inward analytic cuff gluings with the SAME frames, collars, real shift,
and actual two-sector cover. All whole-preimage connectedness, regularity
and line-germ prerequisites are derived from the original annular models.
This does not assert a global atlas on a finite pants quotient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Surfaces Fuchsian Mobius TauCeti.UpperHalfPlane

section
variable (E r x F s y : ℝ)
    (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E)
    (hF : 1 < F) (hs : 0 < s) (hfin : 1 + s < y) (hfout : y + s < F)
local notation "P₀" => HalfPlaneFuchsianGroup.cayleyData (annularPairReflectionHalfPlaneData E r x hE hr hin hout)
local notation "P₁" => HalfPlaneFuchsianGroup.cayleyData (annularPairReflectionHalfPlaneData F s y hF hs hfin hfout)
local notation "ne₀" => annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
local notation "ne₁" => annularPairReflectionDiscGroup_nonElementary F s y hF hs hfin
local notation "no₀" => annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout
local notation "no₁" => annularPairReflectionDiscGroup_noElliptic F s y hF hs hfin hfout
local notation "M" => threeBoundaryQuotientModel P₀ no₀
local notation "N" => threeBoundaryQuotientModel P₁ no₁
local notation "K" => threeBoundaryOpenCore P₀ ne₀
local notation "U" => threeBoundaryOpenCore P₁ ne₁

/-- Equal full original periods on any two actual strict annular pants
produce inward analytic collar maps for every real shift and a genuine
local cover by the two actual closed native sectors. No connectedness,
regularity, boundary-side or chart certificate is supplied. -/
theorem annularPair_cuffs_exists_actual_seam_sector_gluing
    (q : OriginalClosedGeodesic M) (p : OriginalClosedGeodesic N)
    (hqfront : range q.curve ⊆ frontier K) (hpfront : range p.curve ⊆ frontier U)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → MobiusDomainQuotient (P₀).domain))
    (hp : Function.Injective (p.periodic.lift : AddCircle (1 : ℝ) → MobiusDomainQuotient (P₁).domain))
    (hlen : q.length = p.length) :
    ∃ (B C : PSL(2, ℝ))
      (hB : ∀ u : ℝ, (M).halfPlaneCover (B⁻¹ • geodesicLine 1 u) ∈
        q.tubularNeighborhood (collarHalfWidth q.length.toReal)),
      (∀ z ∈ (M).halfPlaneCover ⁻¹' K, 0 < (B • z : ℍ).re) ∧
      (∀ z ∈ (N).halfPlaneCover ⁻¹' U, 0 < (C • z : ℍ).re) ∧
      (range q.curve = range (fun u : ℝ =>
        (M).halfPlaneCover (B⁻¹ • geodesicLine 1 u))) ∧
      (range p.curve = range (fun u : ℝ =>
        (N).halfPlaneCover (C⁻¹ • geodesicLine 1 u))) ∧
      ∀ t : ℝ, ∃ G : q.tubularNeighborhood (collarHalfWidth q.length.toReal) ≃ₜ
          p.tubularNeighborhood (collarHalfWidth p.length.toReal),
        RiemannAnalyticMap q.collarAtlas p.collarAtlas G ∧
        G '' {x | x.val ∈ range q.curve} = {y | y.val ∈ range p.curve} ∧
        (∀ x, x.val ∈ K → (G x).val ∉ closure U) ∧
        (∀ y, y.val ∈ U → (G.symm y).val ∉ closure K) ∧
        (∀ x : ℍ, (B • x).re = 0 →
          ∀ᶠ z in 𝓝 x,
            let w := (C⁻¹ * cyclicBoundaryLift t * B) • z
            ((M).halfPlaneCover z ∈ K ↔ (N).halfPlaneCover w ∉ closure U) ∧
            ((M).halfPlaneCover z ∈ closure K ↔ (N).halfPlaneCover w ∉ U) ∧
            ((M).halfPlaneCover z ∈ closure K ∨ (N).halfPlaneCover w ∈ closure U) ∧
            (((M).halfPlaneCover z ∈ closure K ∧ (N).halfPlaneCover w ∈ closure U) ↔
              (B • z).re = 0)) ∧
        (∀ x : ℍ, (B • x).re = 0 →
          ∀ᶠ z in 𝓝 x, ∃ hz : (M).halfPlaneCover z ∈
            q.tubularNeighborhood (collarHalfWidth q.length.toReal),
            (G ⟨(M).halfPlaneCover z, hz⟩).val =
              (N).halfPlaneCover ((C⁻¹ * cyclicBoundaryLift t * B) • z)) ∧
        ∀ u : ℝ, (G ⟨(M).halfPlaneCover (B⁻¹ • geodesicLine 1 u), hB u⟩).val =
          (N).halfPlaneCover (C⁻¹ • geodesicLine 1 (t - u)) := by
  have hKpants : IsHyperbolicPairOfPants M K :=
    (annularPair_originalCore_isPants_and_compact E r x hE hr hin hout).1
  have hUpants : IsHyperbolicPairOfPants N U :=
    (annularPair_originalCore_isPants_and_compact F s y hF hs hfin hfout).1
  have hKdisc := (threeBoundaryQuotientModel_preimage_openCore_isConnected P₀ ne₀ no₀).isPreconnected
  have hUdisc := (threeBoundaryQuotientModel_preimage_openCore_isConnected P₁ ne₁ no₁).isPreconnected
  exact q.exists_whole_pants_sector_gluing p K U hKpants hUpants hKdisc hUdisc
    hqfront hpfront hq hp hlen

end
end LowDimensionalTopology.Geometry.Hyperbolic
