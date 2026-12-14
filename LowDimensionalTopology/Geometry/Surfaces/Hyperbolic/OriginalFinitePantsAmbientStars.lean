/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalFinitePantsSeamCharts
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.TaggedPantsSeamSectors
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNSigmaCoreTopology

/-! The actual ambient stars for the literal finite pants quotient.
The two-sector hypotheses here are the geometric germs produced by
`exists_whole_pants_ambient_seam`, not quotient-chart hypotheses. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic OAI.Yamabe.Manifolds OAI.Yamabe.Surgery
section Actual
variable {g : ℕ} (inc : OriginalFNCuffIncidence g)
    {Y : Fin (2 * g - 2) → Type} [∀ a, TopologicalSpace (Y a)]
    (R : ∀ a, RiemannSurface (Y a)) (M : ∀ a, HyperbolicSurfaceModel (R a))
    (U : ∀ a, Set (Y a)) (q : ∀ a, Fin 3 → OriginalClosedGeodesic (M a))
    (htrace : ∀ a i, range (q a i).curve ⊆ closure (U a))
    (hsimple : ∀ a i, Function.Injective ((q a i).periodic.lift : AddCircle (1 : ℝ) → Y a))
    (G : ∀ j : Fin (3 * g - 3),
      (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).tubularNeighborhood
          (collarHalfWidth (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).length.toReal) ≃ₜ
        (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).tubularNeighborhood
          (collarHalfWidth (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).length.toReal))
    (hGtrace : ∀ j, G j '' {x | x.val ∈ range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve} =
      {y | y.val ∈ range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve})


variable
    (e : ∀ j : Fin (3 * g - 3),
      OpenPartialHomeomorph (Y (inc.copy (j, 0)).1) (Y (inc.copy (j, 1)).1))
    (hes : ∀ j, (e j).source =
      (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).tubularNeighborhood
        (collarHalfWidth (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).length.toReal))
    (heG : ∀ j x, e j x.val = (G j x).val)


/-- The original finite pants cuff gluing as a closed-domain gluing in
the same tagged ambient surfaces. -/
def originalPantsAmbientStarGlue : StarGlue (Σ a, Y a) := by
  let (a : Fin (2 * g - 2)) : T2Space (Y a) := (R a).t2Space
  exact finiteBoundarySeamGlue {z : Σ a, Y a | z.2 ∈ closure (U z.1)}
    (sigmaCoreAmbient_isClosed (fun a => closure (U a)) (fun _ => isClosed_closure))
    (originalPantsAmbientPairParameter inc R M U q htrace hsimple G hGtrace)
    finitePants_otherSide finitePants_otherSide_involutive
    (originalPantsAmbientSeamMap inc R e)
    (originalPantsAmbientPairParameter_step inc R M U q htrace hsimple G hGtrace e hes heG)

/-- Every actual geometric cuff map supplies the two-sector tiling on
its original tagged ambient neighborhood, for both copies. -/
theorem originalPantsAmbientSeamMap_tile
    (htile : ∀ j x, x ∈ range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve →
      ∀ᶠ z in 𝓝 x,
        (z ∈ closure (U (inc.copy (j, 0)).1) ∨ e j z ∈ closure (U (inc.copy (j, 1)).1)) ∧
        (z ∈ closure (U (inc.copy (j, 0)).1) → e j z ∈ closure (U (inc.copy (j, 1)).1) →
          z ∈ range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve))
    (htileInv : ∀ j y, y ∈ range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve →
      ∀ᶠ w in 𝓝 y,
        (w ∈ closure (U (inc.copy (j, 1)).1) ∨ (e j).symm w ∈ closure (U (inc.copy (j, 0)).1)) ∧
        (w ∈ closure (U (inc.copy (j, 1)).1) → (e j).symm w ∈ closure (U (inc.copy (j, 0)).1) →
          w ∈ range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve))
    (s : Fin (3 * g - 3) × Fin 2) (t : AddCircle (1 : ℝ)) :
    ∀ᶠ z in 𝓝 (originalPantsAmbientPairParameter inc R M U q htrace hsimple G hGtrace s t).val,
      (z ∈ {z : Σ a, Y a | z.2 ∈ closure (U z.1)} ∨
        originalPantsAmbientSeamMap inc R e s z ∈ {z : Σ a, Y a | z.2 ∈ closure (U z.1)}) ∧
      (z ∈ {z : Σ a, Y a | z.2 ∈ closure (U z.1)} →
        originalPantsAmbientSeamMap inc R e s z ∈ {z : Σ a, Y a | z.2 ∈ closure (U z.1)} →
          z ∈ range (fun u => (originalPantsAmbientPairParameter inc R M U q htrace hsimple G hGtrace s u).val)) := by
  let (a : Fin (2 * g - 2)) : Nonempty (Y a) := (R a).connectedSpace.toNonempty
  rcases s with ⟨j, c⟩
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hc with rfl | rfl
  · rw [originalPantsAmbientPairParameter_zero]
    have hh := sigmaAmbientPartialChange_sector_germ (inc.copy (j, 0)).1 (inc.copy (j, 1)).1
      (e j) (fun a => closure (U a)) (range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve)
      ((q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).periodic.lift t)
      (htile j _ (original_cuff_period_mem_trace _ t))
    filter_upwards [hh] with z hz
    refine ⟨hz.1, fun h₁ h₂ => ?_⟩
    rw [originalPantsAmbientPairParameter_range]
    exact hz.2 h₁ h₂
  · rw [originalPantsAmbientPairParameter_one]
    let H := (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).boundaryHomeomorphOfCollar
      (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2) (G j) (hGtrace j)
    let y := H ⟨(q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).periodic.lift t,
      original_cuff_period_mem_trace _ t⟩
    have hh := sigmaAmbientPartialChange_symm_sector_germ (inc.copy (j, 0)).1 (inc.copy (j, 1)).1
      (e j) (fun a => closure (U a)) (range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve)
      y.val (htileInv j _ y.property)
    filter_upwards [hh] with z hz
    have hmap : originalPantsAmbientSeamMap inc R e (j, 1) z =
        (sigmaAmbientPartialChange (inc.copy (j, 0)).1 (inc.copy (j, 1)).1 (e j)).symm z := by
      simp [originalPantsAmbientSeamMap, originalPantsAmbientSeamChange]
    rw [hmap]
    refine ⟨hz.1, fun h₁ h₂ => ?_⟩
    rw [originalPantsAmbientPairParameter_range]
    exact hz.2 h₁ h₂

/-- The star-cover condition follows from the actual whole-pants
geometry, the actual cuff census and the actual paired seam tilings. -/
theorem originalPantsAmbientStarGlue_full
    (hP : ∀ a, IsHyperbolicPairOfPants (M a) (U a))
    (hdisc : ∀ a, IsPreconnected ((M a).discCover ⁻¹' U a))
    (hfront : ∀ a i, range (q a i).curve ⊆ frontier (U a))
    (hcensus : ∀ a, frontier (U a) = ⋃ i, range (q a i).curve)
    (hdis : ∀ a, Pairwise (fun i k : Fin 3 => Disjoint (range (q a i).curve) (range (q a k).curve)))
    (htile : ∀ j x, x ∈ range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve →
      ∀ᶠ z in 𝓝 x,
        (z ∈ closure (U (inc.copy (j, 0)).1) ∨ e j z ∈ closure (U (inc.copy (j, 1)).1)) ∧
        (z ∈ closure (U (inc.copy (j, 0)).1) → e j z ∈ closure (U (inc.copy (j, 1)).1) →
          z ∈ range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve))
    (htileInv : ∀ j y, y ∈ range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve →
      ∀ᶠ w in 𝓝 y,
        (w ∈ closure (U (inc.copy (j, 1)).1) ∨ (e j).symm w ∈ closure (U (inc.copy (j, 0)).1)) ∧
        (w ∈ closure (U (inc.copy (j, 1)).1) → (e j).symm w ∈ closure (U (inc.copy (j, 0)).1) →
          w ∈ range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve))
    : (originalPantsAmbientStarGlue inc R M U q htrace hsimple G hGtrace e hes heG).Full := by
  let (a : Fin (2 * g - 2)) : T2Space (Y a) := (R a).t2Space
  have hreg (a : Fin (2 * g - 2)) : interior (closure (U a)) = U a :=
    original_region_regular_of_native_regular (M a) (U a)
      ((hP a).actual_preimage_regular_line_germs (M a) (U a) (hdisc a)).1
  have hKsigma : {z : Σ a, Y a | z.2 ∈ closure (U z.1)} =
      univ.sigma (fun a => closure (U a)) := by ext z; simp
  apply finiteBoundarySeamGlue_full
    (hσ := finitePants_otherSide_involutive)
    (hF := originalPantsAmbientPairParameter_step inc R M U q htrace hsimple G hGtrace e hes heG)
    (hf := originalPantsAmbientPairParameter_injective inc R M U q htrace hsimple G hGtrace hdis)
  · rintro ⟨j, c⟩ he
    have hh : Equiv.swap (0 : Fin 2) 1 c = c := congrArg Prod.snd he
    have hc : c = 0 ∨ c = 1 := by omega
    rcases hc with rfl | rfl <;> simp at hh
  · intro z hz
    rcases sigma_closedCore_interior_or_frontier U (fun a => (hP a).1) hreg z hz with hi | hf
    · exact Or.inl (by rwa [hKsigma])
    · rw [hcensus z.1] at hf
      obtain ⟨i, hi⟩ := mem_iUnion.mp hf
      obtain ⟨s, hs⟩ := inc.copy.surjective (z.1, i)
      have hm : z ∈ Sigma.mk (inc.copy s).1 '' range (q (inc.copy s).1 (inc.copy s).2).curve := by
        rw [hs]
        exact ⟨z.2, hi, rfl⟩
      rw [← originalPantsAmbientPairParameter_range inc R M U q htrace hsimple G hGtrace s] at hm
      obtain ⟨t, ht⟩ := hm
      exact Or.inr ⟨s, t, ht.symm⟩
  · intro s t
    have hm : (originalPantsAmbientPairParameter inc R M U q htrace hsimple G hGtrace s t).val ∈
        Sigma.mk (inc.copy s).1 '' range (q (inc.copy s).1 (inc.copy s).2).curve := by
      rw [← originalPantsAmbientPairParameter_range inc R M U q htrace hsimple G hGtrace s]
      exact mem_range_self t
    obtain ⟨x, hx, hxe⟩ := hm
    rw [← hxe, hKsigma]
    exact sigma_frontier_not_mem_closedCore_interior U (fun a => (hP a).1) hreg
      ⟨(inc.copy s).1, x⟩ (hfront _ _ hx)
  · exact originalPantsAmbientSeamMap_localHomeomorph inc R M U q htrace hsimple G hGtrace e hes heG
  · exact originalPantsAmbientSeamMap_left inc R M U q htrace hsimple G hGtrace e hes heG
  · exact originalPantsAmbientSeamMap_tile inc R M U q htrace hsimple G hGtrace e htile htileInv

/-- The actual ambient-star quotient is the SAME literal finite quotient
of the original closed cores, via identical representatives. -/
def originalPantsAmbientStarGlue_quotientHomeomorph
    (hdis : ∀ a, Pairwise (fun i k : Fin 3 => Disjoint (range (q a i).curve) (range (q a k).curve))) :
    (originalPantsAmbientStarGlue inc R M U q htrace hsimple G hGtrace e hes heG).M ≃ₜ
      Quotient (originalGeodesicPantsGluingSetoid inc R M U q htrace hsimple hdis
        (fun j => (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).boundaryHomeomorphOfCollar
          (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2) (G j) (hGtrace j))) := by
  let (a : Fin (2 * g - 2)) : T2Space (Y a) := (R a).t2Space
  let β := fun a i => originalPantsCuffParameter (U a) (q a i) (htrace a i)
  let hβ := fun a i => originalPantsCuffParameter_injective (U a) (q a i)
    (htrace a i) (hsimple a i)
  let H := fun j => (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).boundaryHomeomorphOfCollar
    (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2) (G j) (hGtrace j)
  let HC := originalPantsCoreBoundaryMap inc R M U q htrace H
  let f := finitePants_pairEmbedding inc (fun a => closure (U a)) β hβ HC
  have hf := finitePants_pairEmbedding_injective inc (fun a => closure (U a)) β hβ
    (originalPantsCuffParameter_disjoint R M U q htrace hdis) HC
  let E := sigmaCoreAmbientHomeomorph (fun a => closure (U a))
  exact (finiteBoundarySeamGlue_quotientHomeomorph
    (hK := sigmaCoreAmbient_isClosed (fun a => closure (U a)) (fun _ => isClosed_closure))
    (hf := originalPantsAmbientPairParameter_injective inc R M U q htrace hsimple G hGtrace hdis)
    (hσ := finitePants_otherSide_involutive)
    (hF := originalPantsAmbientPairParameter_step inc R M U q htrace hsimple G hGtrace e hes heG)).trans
      (finiteBoundaryTransportQuotientHomeomorph E f hf finitePants_otherSide
        finitePants_otherSide_involutive).symm

end Actual
end LowDimensionalTopology.Geometry.Teichmuller
