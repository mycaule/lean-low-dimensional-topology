/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalWholePantsClosedQuotient
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPrescribedFiniteQuotient

/-! Arbitrary positive prescribed cuff lengths produce an actual closed
Riemann surface on the literal finite annular-pants quotient. The source
pants models, complete original cuff periods and analytic inclusions are
constructed internally. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace
open scoped UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius Fuchsian TauCeti.UpperHalfPlane

/-- The original quotient Riemann surface of the actual strict annular
pants model, with the same ambient quotient topology. -/
abbrev originalFiniteAnnularPantsSurface (E r x : ℝ)
    (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E) :=
  threeBoundaryQuotientRiemannSurface
    (HalfPlaneFuchsianGroup.cayleyData (annularPairReflectionHalfPlaneData E r x hE hr hin hout))

set_option maxHeartbeats 1600000 in
/-- Any positive prescribed cuff lengths give a genuine closed Riemann
surface obtained from the actual original compact annular pants cores,
with all original open pants included analytically. -/
theorem exists_prescribed_original_closed_pants_quotient
    {X₀ : Type} [TopologicalSpace X₀] {R₀ : ClosedRiemannSurface X₀}
    {M₀ : HyperbolicSurfaceModel R₀.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization M₀ inc)
    (hg : 2 ≤ g) (lengths : Fin (3 * g - 3) → Set.Ioi (0 : ℝ))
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
          Disjoint (range (q a i).curve) (range (q a k).curve))),
        ∃ H : ∀ j : Fin (3 * g - 3),
          range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve ≃ₜ
            range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve,
        ∃ S : ClosedRiemannSurface
          (Quotient (originalGeodesicPantsGluingSetoid inc _ N U q htrace hsimple hdis H)),
          (∀ a, IsHyperbolicPairOfPants (N a) (U a)) ∧
          (∀ a i, (q a i).length = ENNReal.ofReal (lengths (inc.copy.symm (a, i)).1 : ℝ)) ∧
          (∀ a, range (fun i => range (q a i).curve) =
            {T | ∃ z ∈ frontier (U a), connectedComponentIn (frontier (U a)) z = T}) ∧
          ∀ a, RiemannAnalyticMap
            ((originalFiniteAnnularPantsSurface (E a) (r a) (x a)
                (hE a) (hr a) (hin a) (hout a)).toRiemannAtlas.liftLocalHomeomorph
              (Subtype.val : U a → _)
              ((annularPair_originalCore_isPants_and_compact
                (E a) (r a) (x a) (hE a) (hr a) (hin a) (hout a)).1.1).isOpenEmbedding_subtypeVal.isLocalHomeomorph)
            S.toRiemannSurface.toRiemannAtlas
            (fun z : U a => Quotient.mk _ ⟨a, ⟨z.val, subset_closure z.property⟩⟩) := by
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
  have hdisc (a : Fin (2 * g - 2)) : IsPreconnected ((N a).discCover ⁻¹' U a) :=
    (threeBoundaryQuotientModel_preimage_openCore_isConnected
      (HalfPlaneFuchsianGroup.cayleyData
        (annularPairReflectionHalfPlaneData (E a) (r a) (x a) (hE a) (hr a) (hin a) (hout a)))
      (annularPairReflectionDiscGroup_nonElementary (E a) (r a) (x a) (hE a) (hr a) (hin a))
      (annularPairReflectionDiscGroup_noElliptic (E a) (r a) (x a) (hE a) (hr a) (hin a) (hout a))).isPreconnected
  have hfull (a : Fin (2 * g - 2)) : frontier (U a) = ⋃ i, range (q a i).curve := by
    apply subset_antisymm
    · intro z hz
      have hm : connectedComponentIn (frontier (U a)) z ∈ range (fun i => range (q a i).curve) := by
        rw [hcensus a]
        exact ⟨z, hz, rfl⟩
      obtain ⟨i, hi⟩ := hm
      exact mem_iUnion.mpr ⟨i, (Set.ext_iff.mp hi z).mpr (mem_connectedComponentIn hz)⟩
    · exact iUnion_subset (fun i => hfront a i)
  have hlen (j : Fin (3 * g - 3)) : (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).length =
      (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).length := by
    rw [hlength, hlength]
    change ENNReal.ofReal (lengths (inc.copy.symm (inc.copy (j, 0))).1 : ℝ) =
      ENNReal.ofReal (lengths (inc.copy.symm (inc.copy (j, 1))).1 : ℝ)
    rw [inc.copy.symm_apply_apply, inc.copy.symm_apply_apply]
  obtain ⟨G, hGtrace, S, hSa⟩ := exists_original_whole_pants_closed_riemann_quotient inc _ N U q ht hs D
    hg hP hdisc hfront hfull hd hlen shifts (fun a => (hP a).2.1)
  exact ⟨E, r, x, hE, hr, hin, hout, q, ht, hs, hd,
    (fun j => (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).boundaryHomeomorphOfCollar
      (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2) (G j) (hGtrace j)),
    S, hP, hlength, hcensus, hSa⟩

end LowDimensionalTopology.Geometry.Teichmuller
