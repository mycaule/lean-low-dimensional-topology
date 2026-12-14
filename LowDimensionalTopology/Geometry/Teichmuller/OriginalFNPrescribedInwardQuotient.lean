/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPrescribedFiniteQuotient
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalInwardCuffGluing
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ConnectedPantsExtension

/-! Arbitrary prescribed positive lengths give actual finite pants
quotients whose SAME analytic collar maps exchange the actual inward sides
in both directions. Full real FN angles are a separate already-proved
adjustment after an actual marked closed surface has been constructed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian Mobius TauCeti.UpperHalfPlane

set_option maxHeartbeats 1600000 in
/-- Actual prescribed pants are glued by maps selected from their true
inward frames. Every map and its inverse sends the original open core to
the complement of the opposite closed core, with exact full collar clock.
No inward-side, connected-lift, pants or quotient certificate is an input. -/
theorem exists_prescribed_original_inward_finite_pants_quotient
    {g : ℕ} (inc : OriginalFNCuffIncidence g)
    (lengths : Fin (3 * g - 3) → Set.Ioi (0 : ℝ))
    (shifts : Fin (3 * g - 3) → ℝ) :
    ∃ (E r x : Fin (2 * g - 2) → ℝ)
      (hE : ∀ a, 1 < E a) (hr : ∀ a, 0 < r a)
      (hin : ∀ a, 1 + r a < x a) (hout : ∀ a, x a + r a < E a),
      let N := fun a => originalFiniteAnnularPantsModel (E a) (r a) (x a) (hE a) (hr a) (hin a) (hout a)
      let U := fun a => originalFiniteAnnularPantsCore (E a) (r a) (x a) (hE a) (hr a) (hin a) (hout a)
      ∃ (q : ∀ a, Fin 3 → OriginalClosedGeodesic (N a))
        (htrace : ∀ a i, range (q a i).curve ⊆ closure (U a))
        (hsimple : ∀ a i, Function.Injective ((q a i).periodic.lift : AddCircle (1 : ℝ) → _))
        (hdis : ∀ a, Pairwise (fun i k : Fin 3 =>
          Disjoint (range (q a i).curve) (range (q a k).curve)))
        (H : ∀ j : Fin (3 * g - 3),
          range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve ≃ₜ
            range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve),
        (∀ a, IsHyperbolicPairOfPants (N a) (U a)) ∧
        (∀ a i, (q a i).length = ENNReal.ofReal (lengths (inc.copy.symm (a, i)).1 : ℝ)) ∧
        (∀ a, range (fun i => range (q a i).curve) =
          {T | ∃ z ∈ frontier (U a), connectedComponentIn (frontier (U a)) z = T}) ∧
        (∀ j, let q₀ := q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2
          let q₁ := q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2
          ∃ (B C : PSL(2, ℝ))
            (hB : ∀ u : ℝ, (N (inc.copy (j, 0)).1).halfPlaneCover
              (B⁻¹ • geodesicLine 1 u) ∈ q₀.tubularNeighborhood (collarHalfWidth q₀.length.toReal))
            (G : q₀.tubularNeighborhood (collarHalfWidth q₀.length.toReal) ≃ₜ
              q₁.tubularNeighborhood (collarHalfWidth q₁.length.toReal))
            (hGtrace : G '' {x | x.val ∈ range q₀.curve} = {y | y.val ∈ range q₁.curve}),
            RiemannAnalyticMap q₀.collarAtlas q₁.collarAtlas G ∧
            (∀ z ∈ (N (inc.copy (j, 0)).1).halfPlaneCover ⁻¹' U (inc.copy (j, 0)).1,
              0 < (B • z : ℍ).re) ∧
            (∀ z ∈ (N (inc.copy (j, 1)).1).halfPlaneCover ⁻¹' U (inc.copy (j, 1)).1,
              0 < (C • z : ℍ).re) ∧
            (∀ z, z.val ∈ U (inc.copy (j, 0)).1 →
              (G z).val ∉ closure (U (inc.copy (j, 1)).1)) ∧
            (∀ z, z.val ∈ U (inc.copy (j, 1)).1 →
              (G.symm z).val ∉ closure (U (inc.copy (j, 0)).1)) ∧
            (∀ u : ℝ, (G ⟨(N (inc.copy (j, 0)).1).halfPlaneCover
              (B⁻¹ • geodesicLine 1 u), hB u⟩).val =
                (N (inc.copy (j, 1)).1).halfPlaneCover
                  (C⁻¹ • geodesicLine 1 (shifts j - u))) ∧
            H j = q₀.boundaryHomeomorphOfCollar q₁ G hGtrace) ∧
        CompactSpace (Quotient (originalGeodesicPantsGluingSetoid inc _ N U q htrace hsimple hdis H)) ∧
        T2Space (Quotient (originalGeodesicPantsGluingSetoid inc _ N U q htrace hsimple hdis H)) := by
  classical
  obtain ⟨E, r, x, hE, hr, hin, hout, q, ht, hs, hd, _oldH, hP, hlength,
    hcensus, _oldCollar, _oldCompact, _oldT2⟩ :=
    exists_prescribed_original_finite_pants_quotient inc lengths shifts
  let N := fun a => originalFiniteAnnularPantsModel (E a) (r a) (x a) (hE a) (hr a) (hin a) (hout a)
  let U := fun a => originalFiniteAnnularPantsCore (E a) (r a) (x a) (hE a) (hr a) (hin a) (hout a)
  have hfront (a : Fin (2 * g - 2)) (i : Fin 3) : range (q a i).curve ⊆ frontier (U a) := by
    obtain ⟨z, _hz, he⟩ := (hcensus a).le (mem_range_self i)
    rw [← he]
    exact connectedComponentIn_subset _ _
  have hconnected (a : Fin (2 * g - 2)) : IsPreconnected ((N a).halfPlaneCover ⁻¹' U a) := by
    let A : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
    change IsPreconnected (A ⁻¹' ((N a).discCover ⁻¹' U a))
    apply A.isPreconnected_preimage.mpr
    exact (threeBoundaryQuotientModel_preimage_openCore_isConnected
      (HalfPlaneFuchsianGroup.cayleyData
        (annularPairReflectionHalfPlaneData (E a) (r a) (x a) (hE a) (hr a) (hin a) (hout a)))
      (annularPairReflectionDiscGroup_nonElementary (E a) (r a) (x a) (hE a) (hr a) (hin a))
      (annularPairReflectionDiscGroup_noElliptic (E a) (r a) (x a) (hE a) (hr a) (hin a) (hout a))).isPreconnected
  have hlen (j : Fin (3 * g - 3)) : (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).length =
      (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).length := by
    rw [hlength, hlength]
    change ENNReal.ofReal (lengths (inc.copy.symm (inc.copy (j, 0))).1 : ℝ) =
      ENNReal.ofReal (lengths (inc.copy.symm (inc.copy (j, 1))).1 : ℝ)
    rw [inc.copy.symm_apply_apply, inc.copy.symm_apply_apply]
  have hcollar (j : Fin (3 * g - 3)) :=
    (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).exists_inward_analytic_collar_gluing
      (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2)
      (U (inc.copy (j, 0)).1) (U (inc.copy (j, 1)).1)
      (hP _).1 (hP _).1 (hconnected _) (hconnected _)
      (hfront _ _) (hfront _ _) (hs _ _) (hs _ _) (hlen j)
  choose B C hB hBin hCin hparameter using hcollar
  have hmap (j : Fin (3 * g - 3)) := hparameter j (shifts j)
  choose G hGa hGt hGout hGiout hclock using hmap
  let H (j : Fin (3 * g - 3)) :=
    (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).boundaryHomeomorphOfCollar
      (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2) (G j) (hGt j)
  refine ⟨E, r, x, hE, hr, hin, hout, q, ht, hs, hd, H, hP, hlength, hcensus, ?_, ?_⟩
  · exact fun j => ⟨B j, C j, hB j, G j, hGt j,
      hGa j, hBin j, hCin j, hGout j, hGiout j, hclock j, rfl⟩
  · exact originalGeodesicPantsGluing_compact_t2 inc _ N U q ht hs hd H (fun a => (hP a).2.1)

end LowDimensionalTopology.Geometry.Teichmuller
