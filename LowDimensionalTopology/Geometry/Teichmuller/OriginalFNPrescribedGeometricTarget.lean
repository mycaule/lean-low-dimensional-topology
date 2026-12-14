/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPrescribedClosedQuotient
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalWholePantsNativeQuotient
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAnnularQuotientGenus
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNQuotientCuffsFromInverseCharts

/-! Arbitrary positive prescribed lengths construct the SAME actual
closed quotient, its native hyperbolic model, its whole original cuff
family with the requested full lengths, and its complete geometric pants
decomposition. A cuff-compatible positive reference marking is separate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace
open scoped UpperHalfPlane MatrixGroups unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius Fuchsian TauCeti.UpperHalfPlane

set_option maxHeartbeats 2000000 in
/-- Positive prescribed lengths construct the complete actual geometric
target, on the literal finite annular-pants quotient and in its own native
hyperbolic model. No target surface, model, cuff or decomposition is input. -/
theorem exists_prescribed_original_geometric_pants_target_with_marking_inputs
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
        ∃ (S : ClosedRiemannSurface
            (Quotient (originalGeodesicPantsGluingSetoid inc _ N U q htrace hsimple hdis H)))
          (Mtarget : HyperbolicSurfaceModel S.toRiemannSurface)
          (c : Fin (3 * g - 3) → OriginalClosedGeodesic Mtarget),
          (∀ a, IsHyperbolicPairOfPants (N a) (U a)) ∧
          (∀ a i, (q a i).length = ENNReal.ofReal (lengths (inc.copy.symm (a, i)).1 : ℝ)) ∧
          (∀ a, range (fun i => range (q a i).curve) =
            {T | ∃ z ∈ frontier (U a), connectedComponentIn (frontier (U a)) z = T}) ∧
          (∀ a, OriginalPositivePantsComparison
            (originalFiniteAnnularPantsSurface (E a) (r a) (x a)
              (hE a) (hr a) (hin a) (hout a)) (U a) (fun i => range (q a i).curve)) ∧
          (∀ j, OriginalAnalyticSeamGerms
            (originalFiniteAnnularPantsSurface (E (inc.copy (j, 0)).1)
              (r (inc.copy (j, 0)).1) (x (inc.copy (j, 0)).1)
              (hE (inc.copy (j, 0)).1) (hr (inc.copy (j, 0)).1)
              (hin (inc.copy (j, 0)).1) (hout (inc.copy (j, 0)).1))
            (originalFiniteAnnularPantsSurface (E (inc.copy (j, 1)).1)
              (r (inc.copy (j, 1)).1) (x (inc.copy (j, 1)).1)
              (hE (inc.copy (j, 1)).1) (hr (inc.copy (j, 1)).1)
              (hin (inc.copy (j, 1)).1) (hout (inc.copy (j, 1)).1))
            (U (inc.copy (j, 0)).1) (U (inc.copy (j, 1)).1)
            (range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve)
            (range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve) (H j)) ∧
          S.HasGenus g ∧
          (∀ j, (c j).length = ENNReal.ofReal (lengths j : ℝ)) ∧
          (∀ j t, (c j).curve t = originalCuffTraceCurve
            (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2)
            (originalGeodesicPantsQuotientCuff inc _ N U q htrace hsimple hdis H j) t) ∧
          (∀ j, Function.Injective ((c j).periodic.lift : AddCircle (1 : ℝ) → _)) ∧
          (∀ j, range (c j).curve =
            range (originalGeodesicPantsQuotientCuff inc _ N U q htrace hsimple hdis H j)) ∧
          (∀ j (u : I), Mtarget.rectifiableCurveLength (originalCuffPrefixPiece (c j) u) =
            (N (inc.copy (j, 0)).1).rectifiableCurveLength
              (originalCuffPrefixPiece (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2) u)) ∧
          Function.Injective (fun j => range (c j).curve) ∧
          IsSimpleGeodesicFamily Mtarget (range (fun j => range (c j).curve)) ∧
          ∃ e : Fin (2 * g - 2) ≃
            {C : Set (Quotient (originalGeodesicPantsGluingSetoid inc _ N U q htrace hsimple hdis H)) //
              C ∈ geodesicComplementComponents (range (fun j => range (c j).curve))},
            (∀ a, (e a).val = range
              (originalGeodesicPantsQuotientOpenPiece inc _ N U q htrace hsimple hdis H a)) ∧
            (∀ C ∈ geodesicComplementComponents (range (fun j => range (c j).curve)),
              IsHyperbolicPairOfPants Mtarget C) ∧
            IsGeodesicDecomposingSystem Mtarget (range (fun j => range (c j).curve)) := by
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
  obtain ⟨G, hGtrace, hseams, S, P, hcore, ι, T, hcover, ha, hSL, hInv⟩ :=
    exists_original_whole_pants_closed_native_quotient_with_seam_germs inc _ N U q ht hs D
      hg hP hdisc hfront hfull hd hlen shifts (fun a => (hP a).2.1)
  let H := fun j => (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).boundaryHomeomorphOfCollar
    (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2) (G j) (hGtrace j)
  have hSgenus : S.HasGenus g := originalAnnularPantsGluing_hasGenus (by omega) inc E r x hE hr hin hout
    q ht hs hd hcensus H S
  let Mtarget : HyperbolicSurfaceModel S.toRiemannSurface := (S.hyperbolicOfGenusGeTwo hg hSgenus).model
  obtain ⟨c, hclock, hsimple, htrace, hprefix, hlengthTarget, hdistinct, hfamily,
    pieceEquiv, hpieceEquiv, hpantsTarget, hmax⟩ :=
    exists_originalGeodesicPantsQuotient_decomposition_of_inverse_charts inc _ N U q ht hs hd H
      hP hcensus S Mtarget T hcover ha hSL P hcore hInv
  have htargetLength (j : Fin (3 * g - 3)) : (c j).length = ENNReal.ofReal (lengths j : ℝ) := by
    rw [hlengthTarget, hlength]
    change ENNReal.ofReal (lengths (inc.copy.symm (inc.copy (j, 0))).1 : ℝ) = _
    rw [inc.copy.symm_apply_apply]
  have hpositive (a : Fin (2 * g - 2)) : OriginalPositivePantsComparison
      (originalFiniteAnnularPantsSurface (E a) (r a) (x a)
        (hE a) (hr a) (hin a) (hout a)) (U a) (fun i => range (q a i).curve) := by
    have hinj : Function.Injective (fun i => range (q a i).curve) := by
      intro i k he
      by_contra hik
      have hmem : (q a i).curve 0 ∈ range (q a k).curve :=
        (Set.ext_iff.mp he ((q a i).curve 0)).mp (mem_range_self 0)
      exact (Set.disjoint_left.mp (hd a hik)) (mem_range_self 0) hmem
    exact exists_positive_annular_labelled_pants_ambient_chart
      (E a) (r a) (x a) (hE a) (hr a) (hin a) (hout a)
      (fun i => range (q a i).curve) hinj (hcensus a)
  exact ⟨E, r, x, hE, hr, hin, hout, q, ht, hs, hd, H, S, Mtarget, c,
    hP, hlength, hcensus, hpositive, hseams, hSgenus,
    htargetLength, hclock, hsimple, htrace, hprefix, hdistinct, hfamily,
    pieceEquiv, hpieceEquiv, hpantsTarget, hmax⟩

set_option maxHeartbeats 2000000 in
/-- Positive prescribed lengths construct the complete actual geometric
target, on the literal finite annular-pants quotient and in its own native
hyperbolic model. No target surface, model, cuff or decomposition is input. -/
theorem exists_prescribed_original_geometric_pants_target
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
        ∃ (S : ClosedRiemannSurface
            (Quotient (originalGeodesicPantsGluingSetoid inc _ N U q htrace hsimple hdis H)))
          (Mtarget : HyperbolicSurfaceModel S.toRiemannSurface)
          (c : Fin (3 * g - 3) → OriginalClosedGeodesic Mtarget),
          S.HasGenus g ∧
          (∀ j, (c j).length = ENNReal.ofReal (lengths j : ℝ)) ∧
          (∀ j t, (c j).curve t = originalCuffTraceCurve
            (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2)
            (originalGeodesicPantsQuotientCuff inc _ N U q htrace hsimple hdis H j) t) ∧
          (∀ j, Function.Injective ((c j).periodic.lift : AddCircle (1 : ℝ) → _)) ∧
          (∀ j, range (c j).curve =
            range (originalGeodesicPantsQuotientCuff inc _ N U q htrace hsimple hdis H j)) ∧
          (∀ j (u : I), Mtarget.rectifiableCurveLength (originalCuffPrefixPiece (c j) u) =
            (N (inc.copy (j, 0)).1).rectifiableCurveLength
              (originalCuffPrefixPiece (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2) u)) ∧
          Function.Injective (fun j => range (c j).curve) ∧
          IsSimpleGeodesicFamily Mtarget (range (fun j => range (c j).curve)) ∧
          ∃ e : Fin (2 * g - 2) ≃
            {C : Set (Quotient (originalGeodesicPantsGluingSetoid inc _ N U q htrace hsimple hdis H)) //
              C ∈ geodesicComplementComponents (range (fun j => range (c j).curve))},
            (∀ a, (e a).val = range
              (originalGeodesicPantsQuotientOpenPiece inc _ N U q htrace hsimple hdis H a)) ∧
            (∀ C ∈ geodesicComplementComponents (range (fun j => range (c j).curve)),
              IsHyperbolicPairOfPants Mtarget C) ∧
            IsGeodesicDecomposingSystem Mtarget (range (fun j => range (c j).curve)) := by
  obtain ⟨E, r, x, hE, hr, hin, hout, q, ht, hs, hd, H, S, Mtarget, c,
    _hP, _hsourceLength, _hcensus, _hpositive, _hseams, htarget⟩ :=
    exists_prescribed_original_geometric_pants_target_with_marking_inputs D hg lengths shifts
  exact ⟨E, r, x, hE, hr, hin, hout, q, ht, hs, hd, H, S, Mtarget, c, htarget⟩

end LowDimensionalTopology.Geometry.Teichmuller
