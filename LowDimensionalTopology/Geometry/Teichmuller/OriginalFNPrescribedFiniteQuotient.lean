/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNGeodesicPantsQuotient
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.PrescribedOriginalPants
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalCoreArea

/-! Every positive prescribed cuff vector supplies actual annular pants
and an actual compact Hausdorff finite cuff quotient, retaining the same
analytic collar maps and their prescribed real arclength shifts. No global surface
atlas, genus, smooth reference marking or exact real FN branch realization
is claimed by this finite topology construction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian Mobius TauCeti.UpperHalfPlane

/-- The concrete original annular quotient model attached to its three
real mirror parameters. -/
abbrev originalFiniteAnnularPantsModel (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
    (hin : 1 + r < x) (hout : x + r < E) :=
  threeBoundaryQuotientModel
    (HalfPlaneFuchsianGroup.cayleyData (annularPairReflectionHalfPlaneData E r x hE hr hin hout))
    (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)

/-- The literal open Nielsen core of the same original annular model. -/
abbrev originalFiniteAnnularPantsCore (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
    (hin : 1 + r < x) (hout : x + r < E) :=
  threeBoundaryOpenCore
    (HalfPlaneFuchsianGroup.cayleyData (annularPairReflectionHalfPlaneData E r x hE hr hin hout))
    (annularPairReflectionDiscGroup_nonElementary E r x hE hr hin)

set_option maxHeartbeats 1600000 in
/-- Arbitrary positive prescribed cuff lengths produce all actual compact
pants cores, their three labelled full original periods, and a compact
Hausdorff finite quotient along actual analytic collar boundary maps.
The two cuff labels of a self-gluing remain separate before quotienting. -/
theorem exists_prescribed_original_finite_pants_quotient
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
            (∀ u : ℝ, (G ⟨(N (inc.copy (j, 0)).1).halfPlaneCover
              (B⁻¹ • geodesicLine 1 u), hB u⟩).val =
                (N (inc.copy (j, 1)).1).halfPlaneCover
                  (C⁻¹ • geodesicLine 1 (shifts j - u))) ∧
            H j = q₀.boundaryHomeomorphOfCollar q₁ G hGtrace) ∧
        CompactSpace (Quotient (originalGeodesicPantsGluingSetoid inc _ N U q htrace hsimple hdis H)) ∧
        T2Space (Quotient (originalGeodesicPantsGluingSetoid inc _ N U q htrace hsimple hdis H)) := by
  classical
  let ℓ (a : Fin (2 * g - 2)) (i : Fin 3) : ℝ := lengths (inc.copy.symm (a, i)).1
  have hex (a : Fin (2 * g - 2)) := exists_prescribed_original_annular_pants
    annularPairBoundaryRecognition (ℓ a 0) (ℓ a 1) (ℓ a 2)
      (lengths _).property (lengths _).property (lengths _).property
  choose E r x hE hr hin hout q hP _hcompact hq hdistinct hcensus using hex
  let N := fun a => originalFiniteAnnularPantsModel (E a) (r a) (x a) (hE a) (hr a) (hin a) (hout a)
  let U := fun a => originalFiniteAnnularPantsCore (E a) (r a) (x a) (hE a) (hr a) (hin a) (hout a)
  have hlength (a : Fin (2 * g - 2)) (i : Fin 3) :
      (q a i).length = ENNReal.ofReal (lengths (inc.copy.symm (a, i)).1 : ℝ) := by
    have hi := (hq a i).2.2
    fin_cases i <;> exact hi
  have hs (a : Fin (2 * g - 2)) (i : Fin 3) :
      Function.Injective ((q a i).periodic.lift : AddCircle (1 : ℝ) → _) := (hq a i).2.1
  have hfront (a : Fin (2 * g - 2)) (i : Fin 3) : range (q a i).curve ⊆ frontier (U a) := by
    have hi := (hcensus a).le (mem_range_self i)
    obtain ⟨z, _hz, he⟩ := hi
    rw [← he]
    exact connectedComponentIn_subset _ _
  have ht (a : Fin (2 * g - 2)) (i : Fin 3) : range (q a i).curve ⊆ closure (U a) :=
    (hfront a i).trans frontier_subset_closure
  have hd (a : Fin (2 * g - 2)) :
      Pairwise (fun i k : Fin 3 => Disjoint (range (q a i).curve) (range (q a k).curve)) := by
    intro i k hik
    apply disjoint_left.mpr
    intro y hyi hyk
    have hi := (hcensus a).le (mem_range_self i)
    have hk := (hcensus a).le (mem_range_self k)
    obtain ⟨z, _hz, hez⟩ := hi
    obtain ⟨w, _hw, hew⟩ := hk
    have hyz : y ∈ connectedComponentIn (frontier (U a)) z := hez.symm ▸ hyi
    have hyw : y ∈ connectedComponentIn (frontier (U a)) w := hew.symm ▸ hyk
    apply hik
    apply hdistinct a
    exact hez.symm.trans (((connectedComponentIn_eq hyz).trans
      (connectedComponentIn_eq hyw).symm).trans hew)
  have hlen (j : Fin (3 * g - 3)) : (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).length =
      (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).length := by
    rw [hlength, hlength]
    change ENNReal.ofReal (lengths (inc.copy.symm (inc.copy (j, 0))).1 : ℝ) =
      ENNReal.ofReal (lengths (inc.copy.symm (inc.copy (j, 1))).1 : ℝ)
    rw [inc.copy.symm_apply_apply, inc.copy.symm_apply_apply]
  obtain ⟨H, hcollar, hcompact, ht2⟩ := exists_original_finite_geodesic_pants_quotient inc _ N U q
    (fun a => (hP a).2.1) ht hs hd hlen shifts
  exact ⟨E, r, x, hE, hr, hin, hout, q, ht, hs, hd, H, hP, hlength, hcensus, hcollar, hcompact, ht2⟩

end LowDimensionalTopology.Geometry.Teichmuller
