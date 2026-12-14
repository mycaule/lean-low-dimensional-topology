/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalWholePantsFiniteSeams
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.SigmaAmbientAnalyticChange

/-! Actual analytic quotient atlases on the literal original finite
pants quotient, with its original open pants analytically included. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic OAI.Yamabe.Manifolds OAI.Yamabe.Surgery
section Actual
variable {g : ℕ} (inc : OriginalFNCuffIncidence g)
    {Y : Fin (2 * g - 2) → Type} [∀ a, TopologicalSpace (Y a)]
    [∀ a, Nonempty (Y a)]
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




omit [∀ a, Nonempty (Y a)] in
include hes heG in
/-- The actual ambient seam has precisely the original target collar,
since its original source collar maps onto that collar by the SAME G. -/
theorem originalPantsAmbientSeamChange_target_eq (j : Fin (3 * g - 3)) :
    (e j).target = (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).tubularNeighborhood
      (collarHalfWidth (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).length.toReal) := by
  rw [← (e j).image_source_eq_target, hes j]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [heG j ⟨x, hx⟩]
    exact (G j ⟨x, hx⟩).property
  · intro hy
    let y' : (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).tubularNeighborhood
        (collarHalfWidth (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).length.toReal) := ⟨y, hy⟩
    refine ⟨(G j).symm y' |>.val, ((G j).symm y').property, ?_⟩
    rw [heG, (G j).apply_symm_apply]

/-- The chosen actual original collar changes give all analytic face
neighborhoods required for descent; no target atlas is assumed. -/
theorem originalPantsAmbientStarGlue_analytic_faces
    (het : ∀ j, (e j).target =
      (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).tubularNeighborhood
        (collarHalfWidth (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).length.toReal))
    (hea : ∀ j, RiemannAnalyticMap (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).collarAtlas
      (R (inc.copy (j, 1)).1).toRiemannAtlas (fun x => e j x.val))
    (heaInv : ∀ j, RiemannAnalyticMap (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).collarAtlas
      (R (inc.copy (j, 0)).1).toRiemannAtlas (fun y => (e j).symm y.val)) :
    ∀ l, ∀ x ∈ (originalPantsAmbientStarGlue inc R M U q htrace hsimple G hGtrace e hes heG).d l,
      ∃ (s : Set (Σ a, Y a)) (hs : IsOpen s), x ∈ s ∧
        RiemannAnalyticMap
          ((RiemannAtlas.sigma (fun a => (R a).toRiemannAtlas)).liftLocalHomeomorph
            (Subtype.val : s → Σ a, Y a) hs.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
          (RiemannAtlas.sigma (fun a => (R a).toRiemannAtlas))
          (fun z : s => (originalPantsAmbientStarGlue inc R M U q htrace hsimple G hGtrace e hes heG).f l z.val) := by
  rintro ⟨j, c⟩ x ⟨t, rfl⟩
  have hc : c = 0 ∨ c = 1 := by omega
  have hs := originalPantsAmbientPairParameter_zero_source inc R M U q htrace hsimple G hGtrace e hes j t
  rcases hc with rfl | rfl
  · refine ⟨(originalPantsAmbientSeamChange inc R e j).source,
      (originalPantsAmbientSeamChange inc R e j).open_source, hs, ?_⟩
    exact sigmaAmbientPartialChange_analytic_of_source_eq
      (fun a => (R a).toRiemannAtlas) (inc.copy (j, 0)).1 (inc.copy (j, 1)).1 (e j) _
      ((q _ _).isOpen_tubularNeighborhood _ (collarHalfWidth_pos (q _ _).length_toReal_pos))
      (hes j) (hea j)
  · have he := originalPantsAmbientPairParameter_step_zero inc R M U q htrace hsimple G hGtrace e heG j t
    have ht : (originalPantsAmbientPairParameter inc R M U q htrace hsimple G hGtrace (j, 1) t).val ∈
        (originalPantsAmbientSeamChange inc R e j).symm.source := he ▸
      (originalPantsAmbientSeamChange inc R e j).map_source hs
    refine ⟨(originalPantsAmbientSeamChange inc R e j).symm.source,
      (originalPantsAmbientSeamChange inc R e j).symm.open_source, ht, ?_⟩
    have ha := sigmaAmbientPartialChange_symm_analytic_of_target_eq
      (fun a => (R a).toRiemannAtlas) (inc.copy (j, 0)).1 (inc.copy (j, 1)).1 (e j) _
      ((q _ _).isOpen_tubularNeighborhood _ (collarHalfWidth_pos (q _ _).length_toReal_pos))
      (het j) (heaInv j)
    convert ha using 1 <;> rfl

end Actual
end LowDimensionalTopology.Geometry.Teichmuller
