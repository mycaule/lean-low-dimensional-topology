/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalWholePantsFiniteSeams
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticLifting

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



/-- Transport the actual star atlas to the literal original finite
closed-core quotient, keeping every original pants interior analytic. -/
theorem originalPantsAmbientStarGlue_analytic_quotient
    (hopen : ∀ a, IsOpen (U a))
    (hdis : ∀ a, Pairwise (fun i k : Fin 3 => Disjoint (range (q a i).curve) (range (q a k).curve)))
    (p : (Σ a, Y a) → (originalPantsAmbientStarGlue inc R M U q htrace hsimple G hGtrace e hes heG).M)
    (hp : (originalPantsAmbientStarGlue inc R M U q htrace hsimple G hGtrace e hes heG).QuotientConditions p)
    (hface : ∀ l, ∀ x ∈ (originalPantsAmbientStarGlue inc R M U q htrace hsimple G hGtrace e hes heG).d l,
      ∃ (s : Set (Σ a, Y a)) (hs : IsOpen s), x ∈ s ∧
        RiemannAnalyticMap
          ((RiemannAtlas.sigma (fun a => (R a).toRiemannAtlas)).liftLocalHomeomorph
            (Subtype.val : s → Σ a, Y a) hs.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
          (RiemannAtlas.sigma (fun a => (R a).toRiemannAtlas))
          (fun z : s => (originalPantsAmbientStarGlue inc R M U q htrace hsimple G hGtrace e hes heG).f l z.val)) :
    ∃ B : RiemannAtlas (Quotient (originalGeodesicPantsGluingSetoid inc R M U q htrace hsimple hdis
        (fun j => (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).boundaryHomeomorphOfCollar
          (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2) (G j) (hGtrace j)))),
      ∀ a, RiemannAnalyticMap
        ((R a).toRiemannAtlas.liftLocalHomeomorph (Subtype.val : U a → Y a)
          (hopen a).isOpenEmbedding_subtypeVal.isLocalHomeomorph) B
        (fun x : U a => Quotient.mk _ ⟨a, ⟨x.val, subset_closure x.property⟩⟩) := by
  let (a : Fin (2 * g - 2)) : T2Space (Y a) := (R a).t2Space
  let (a : Fin (2 * g - 2)) : Nonempty (Y a) := (R a).connectedSpace.toNonempty
  let A := RiemannAtlas.sigma (fun a => (R a).toRiemannAtlas)
  let Γ := originalPantsAmbientStarGlue inc R M U q htrace hsimple G hGtrace e hes heG
  obtain ⟨s, hs, hKs, _hcover, C, hpa⟩ := exists_analytic_star_quotient_atlas A Γ p hp hface
  let E := originalPantsAmbientStarGlue_quotientHomeomorph inc R M U q htrace hsimple G hGtrace e hes heG hdis
  let B := C.liftLocalHomeomorph E.symm E.symm.isLocalHomeomorph
  have hEi : RiemannAnalyticMap B C E.symm := C.liftLocalHomeomorph_projection_analytic _ _
  have hE : RiemannAnalyticMap C B E := riemannAnalyticMap_homeomorph_symm E.symm hEi
  have hErep (x : Σ a, closure (U a)) :
      E (Γ.proj (sigmaCoreAmbientHomeomorph (fun a => closure (U a)) x)) = Quotient.mk _ x := by
    change Quotient.mk _ ((sigmaCoreAmbientHomeomorph (fun a => closure (U a))).symm
      (sigmaCoreAmbientHomeomorph (fun a => closure (U a)) x)) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  refine ⟨B, fun a => ?_⟩
  let D := (R a).toRiemannAtlas.liftLocalHomeomorph (Subtype.val : U a → Y a)
    (hopen a).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  let f : U a → s := fun x => ⟨⟨a, x.val⟩, hKs (subset_closure x.property)⟩
  have hf : RiemannAnalyticMap D
      (A.liftLocalHomeomorph (Subtype.val : s → Σ a, Y a)
        hs.isOpenEmbedding_subtypeVal.isLocalHomeomorph) f := by
    apply RiemannAnalyticMap.of_comp_localHomeomorph
      (A.liftLocalHomeomorph_projection_analytic _ _)
      hs.isOpenEmbedding_subtypeVal.isLocalHomeomorph
      ((continuous_sigmaMk.comp continuous_subtype_val).subtype_mk _)
    exact (RiemannAtlas.sigma_mk_analytic (fun a => (R a).toRiemannAtlas) a).comp
      ((R a).toRiemannAtlas.liftLocalHomeomorph_projection_analytic _ _)
  have ha := hE.comp (hpa.comp hf)
  have he : E ∘ (fun z : s => p z.val) ∘ f =
      (fun x : U a => Quotient.mk _ ⟨a, ⟨x.val, subset_closure x.property⟩⟩) := by
    funext x
    change E (p ⟨a, x.val⟩) = _
    rw [hp.eq_proj (subset_closure x.property)]
    exact hErep ⟨a, ⟨x.val, subset_closure x.property⟩⟩
  rw [he] at ha
  exact ha

end Actual
end LowDimensionalTopology.Geometry.Teichmuller
