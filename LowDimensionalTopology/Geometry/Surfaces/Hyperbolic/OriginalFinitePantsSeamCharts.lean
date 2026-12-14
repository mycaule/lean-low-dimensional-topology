/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffAmbientSeam
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.FinitePantsAmbientCore
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNGeodesicPantsQuotient
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticStarQuotient
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.SigmaAtlas

/-! The actual geometric seam maps on the original finite pants cores.
All copy labels and original point values are kept when the ambient
partial changes are assembled. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic OAI.Yamabe.Manifolds OAI.Yamabe.Surgery

section Parameters
variable {g : ℕ} (inc : OriginalFNCuffIncidence g)
    {B : Type} [TopologicalSpace B] [CompactSpace B]
    (Core : Fin (2 * g - 2) → Type)
    [∀ a, TopologicalSpace (Core a)] [∀ a, T2Space (Core a)]
    (β : ∀ a, Fin 3 → C(B, Core a))
    (hβ : ∀ a i, Function.Injective (β a i))
    (H : ∀ j : Fin (3 * g - 3),
      range (β (inc.copy (j, 0)).1 (inc.copy (j, 0)).2) ≃ₜ
        range (β (inc.copy (j, 1)).1 (inc.copy (j, 1)).2))

theorem finitePants_pairEmbedding_zero (j : Fin (3 * g - 3)) (t : B) :
    finitePants_pairEmbedding inc Core β hβ H (j, 0) t =
      ⟨(inc.copy (j, 0)).1, β (inc.copy (j, 0)).1 (inc.copy (j, 0)).2 t⟩ := rfl

theorem finitePants_pairEmbedding_one (j : Fin (3 * g - 3)) (t : B) :
    finitePants_pairEmbedding inc Core β hβ H (j, 1) t =
      ⟨(inc.copy (j, 1)).1,
        (H j ⟨β (inc.copy (j, 0)).1 (inc.copy (j, 0)).2 t, mem_range_self t⟩).val⟩ := by
  let e₀ := finitePants_cuffParameterHomeomorph Core β hβ
    (inc.copy (j, 0)).1 (inc.copy (j, 0)).2
  let e₁ := finitePants_cuffParameterHomeomorph Core β hβ
    (inc.copy (j, 1)).1 (inc.copy (j, 1)).2
  change (⟨(inc.copy (j, 1)).1, (e₁ (e₁.symm (H j (e₀ t)))).val⟩ : Σ a, Core a) = _
  rw [e₁.apply_symm_apply]
  rfl
end Parameters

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

local notation "H" => fun j =>
  OriginalClosedGeodesic.boundaryHomeomorphOfCollar
    (q (Prod.fst (OriginalFNCuffIncidence.copy inc (j, 0))) (Prod.snd (OriginalFNCuffIncidence.copy inc (j, 0))))
    (q (Prod.fst (OriginalFNCuffIncidence.copy inc (j, 1))) (Prod.snd (OriginalFNCuffIncidence.copy inc (j, 1))))
    (G j) (hGtrace j)

/-- Actual cuff parameters in the actual ambient disjoint union. -/
def originalPantsAmbientPairParameter (s : Fin (3 * g - 3) × Fin 2) :
    C(AddCircle (1 : ℝ), {z : Σ a, Y a | z.2 ∈ closure (U z.1)}) := by
  let (a : Fin (2 * g - 2)) : T2Space (Y a) := (R a).t2Space
  exact finiteBoundaryTransportParameter (sigmaCoreAmbientHomeomorph (fun a => closure (U a)))
    (finitePants_pairEmbedding inc (fun a => closure (U a))
      (fun a i => originalPantsCuffParameter (U a) (q a i) (htrace a i))
      (fun a i => originalPantsCuffParameter_injective _ _ _ (hsimple a i))
      (originalPantsCoreBoundaryMap inc R M U q htrace H)) s

theorem originalPantsAmbientPairParameter_zero (j : Fin (3 * g - 3))
    (t : AddCircle (1 : ℝ)) :
    (originalPantsAmbientPairParameter inc R M U q htrace hsimple G hGtrace (j, 0) t).val =
      ⟨(inc.copy (j, 0)).1, (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).periodic.lift t⟩ := rfl

theorem originalPantsAmbientPairParameter_one (j : Fin (3 * g - 3))
    (t : AddCircle (1 : ℝ)) :
    (originalPantsAmbientPairParameter inc R M U q htrace hsimple G hGtrace (j, 1) t).val =
      ⟨(inc.copy (j, 1)).1,
        (H j ⟨(q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).periodic.lift t,
          original_cuff_period_mem_trace _ t⟩).val⟩ := by
  let (a : Fin (2 * g - 2)) : T2Space (Y a) := (R a).t2Space
  let β := fun a i => originalPantsCuffParameter (U a) (q a i) (htrace a i)
  let hβ := fun a i => originalPantsCuffParameter_injective (U a) (q a i)
    (htrace a i) (hsimple a i)
  let HC := originalPantsCoreBoundaryMap inc R M U q htrace H
  change (sigmaCoreAmbientHomeomorph (fun a => closure (U a))
    (finitePants_pairEmbedding inc _ β hβ HC (j, 1) t)).val = _
  rw [finitePants_pairEmbedding_one]
  change (⟨(inc.copy (j, 1)).1,
    (HC j ⟨β (inc.copy (j, 0)).1 (inc.copy (j, 0)).2 t, mem_range_self t⟩).val.val⟩ : Σ a, Y a) = _
  let z := (originalPantsCuffTraceHomeomorph (U (inc.copy (j, 0)).1)
    (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2) (htrace _ _))
      ⟨β (inc.copy (j, 0)).1 (inc.copy (j, 0)).2 t, mem_range_self t⟩
  let e₁ := originalPantsCuffTraceHomeomorph (U (inc.copy (j, 1)).1)
    (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2) (htrace _ _)
  have he := congrArg (fun w => w.val) (e₁.apply_symm_apply (H j z))
  exact congrArg (Sigma.mk (inc.copy (j, 1)).1) he
/-- The whole actual cuff trace, with its original piece label. -/
theorem originalPantsAmbientPairParameter_range (s : Fin (3 * g - 3) × Fin 2) :
    range (fun t => (originalPantsAmbientPairParameter inc R M U q htrace hsimple G hGtrace s t).val) =
      Sigma.mk (inc.copy s).1 '' range (q (inc.copy s).1 (inc.copy s).2).curve := by
  rcases s with ⟨j, c⟩
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hc with rfl | rfl
  · ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, original_cuff_period_mem_trace _ t,
        (originalPantsAmbientPairParameter_zero inc R M U q htrace hsimple G hGtrace j t).symm⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨(t : AddCircle (1 : ℝ)),
        originalPantsAmbientPairParameter_zero inc R M U q htrace hsimple G hGtrace j (t : AddCircle (1 : ℝ))⟩
  · ext z
    constructor
    · rintro ⟨t, rfl⟩
      dsimp only
      rw [originalPantsAmbientPairParameter_one]
      exact ⟨_, (H j _).property, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx⟩ := (H j).surjective ⟨y, hy⟩
      obtain ⟨t, ht⟩ := x.property
      refine ⟨(t : AddCircle (1 : ℝ)), ?_⟩
      dsimp only
      rw [originalPantsAmbientPairParameter_one]
      have he : (⟨(q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).periodic.lift
          (t : AddCircle (1 : ℝ)), original_cuff_period_mem_trace _ _⟩ :
          range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve) = x := Subtype.ext ht
      rw [he, hx]

variable
    (e : ∀ j : Fin (3 * g - 3),
      OpenPartialHomeomorph (Y (inc.copy (j, 0)).1) (Y (inc.copy (j, 1)).1))
    (hes : ∀ j, (e j).source =
      (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).tubularNeighborhood
        (collarHalfWidth (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).length.toReal))
    (heG : ∀ j x, e j x.val = (G j x).val)

/-- The SAME actual geometric seam, extended to the tagged ambient
surfaces; its actual inverse is used for the opposite copy. -/
def originalPantsAmbientSeamChange (j : Fin (3 * g - 3)) :
    OpenPartialHomeomorph (Σ a, Y a) (Σ a, Y a) := by
  let (a : Fin (2 * g - 2)) : Nonempty (Y a) := (R a).connectedSpace.toNonempty
  exact sigmaAmbientPartialChange (inc.copy (j, 0)).1 (inc.copy (j, 1)).1 (e j)

def originalPantsAmbientSeamMap (s : Fin (3 * g - 3) × Fin 2) : (Σ a, Y a) → Σ a, Y a :=
  if s.2 = 0 then originalPantsAmbientSeamChange inc R e s.1
  else (originalPantsAmbientSeamChange inc R e s.1).symm

include hes in
theorem originalPantsAmbientPairParameter_zero_source (j : Fin (3 * g - 3))
    (t : AddCircle (1 : ℝ)) :
    (originalPantsAmbientPairParameter inc R M U q htrace hsimple G hGtrace (j, 0) t).val ∈
      (originalPantsAmbientSeamChange inc R e j).source := by
  let (a : Fin (2 * g - 2)) : Nonempty (Y a) := (R a).connectedSpace.toNonempty
  rw [originalPantsAmbientPairParameter_zero]
  change (⟨(inc.copy (j, 0)).1, _⟩ : Σ a, Y a) ∈
    (sigmaAmbientPartialChange _ _ (e j)).source
  rw [sigmaAmbientPartialChange_source, hes]
  exact ⟨_, (q _ _).trace_subset_tubularNeighborhood _
    (collarHalfWidth_pos (q _ _).length_toReal_pos) (original_cuff_period_mem_trace _ t), rfl⟩

include heG in
theorem originalPantsAmbientPairParameter_step_zero (j : Fin (3 * g - 3))
    (t : AddCircle (1 : ℝ)) :
    originalPantsAmbientSeamChange inc R e j
      (originalPantsAmbientPairParameter inc R M U q htrace hsimple G hGtrace (j, 0) t).val =
        (originalPantsAmbientPairParameter inc R M U q htrace hsimple G hGtrace (j, 1) t).val := by
  let (a : Fin (2 * g - 2)) : Nonempty (Y a) := (R a).connectedSpace.toNonempty
  rw [originalPantsAmbientPairParameter_zero, originalPantsAmbientPairParameter_one]
  change sigmaAmbientPartialChange _ _ (e j) ⟨_, _⟩ = _
  rw [sigmaAmbientPartialChange_apply]
  apply congrArg (Sigma.mk (inc.copy (j, 1)).1)
  exact (heG j ⟨_, (q _ _).trace_subset_tubularNeighborhood _
    (collarHalfWidth_pos (q _ _).length_toReal_pos) (original_cuff_period_mem_trace _ t)⟩).trans
      ((q _ _).boundaryHomeomorphOfCollar_apply _ (G j) (hGtrace j)
        ⟨_, original_cuff_period_mem_trace _ t⟩).symm

include hes heG in
theorem originalPantsAmbientPairParameter_step (s : Fin (3 * g - 3) × Fin 2)
    (t : AddCircle (1 : ℝ)) :
    originalPantsAmbientSeamMap inc R e s
      (originalPantsAmbientPairParameter inc R M U q htrace hsimple G hGtrace s t).val =
        (originalPantsAmbientPairParameter inc R M U q htrace hsimple G hGtrace
          (finitePants_otherSide s) t).val := by
  rcases s with ⟨j, c⟩
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hc with rfl | rfl
  · simpa [originalPantsAmbientSeamMap, finitePants_otherSide] using
      originalPantsAmbientPairParameter_step_zero inc R M U q htrace hsimple G hGtrace e heG j t
  · have hs := originalPantsAmbientPairParameter_zero_source inc R M U q htrace hsimple G hGtrace e hes j t
    have he := originalPantsAmbientPairParameter_step_zero inc R M U q htrace hsimple G hGtrace e heG j t
    simpa [originalPantsAmbientSeamMap, finitePants_otherSide, ← he] using
      (originalPantsAmbientSeamChange inc R e j).left_inv hs

include hes heG in
theorem originalPantsAmbientSeamMap_localHomeomorph (s : Fin (3 * g - 3) × Fin 2)
    (t : AddCircle (1 : ℝ)) :
    LocalHomeomorphismAt (originalPantsAmbientSeamMap inc R e s)
      (originalPantsAmbientPairParameter inc R M U q htrace hsimple G hGtrace s t).val := by
  rcases s with ⟨j, c⟩
  have hc : c = 0 ∨ c = 1 := by omega
  have hs := originalPantsAmbientPairParameter_zero_source inc R M U q htrace hsimple G hGtrace e hes j t
  rcases hc with rfl | rfl
  · exact ⟨originalPantsAmbientSeamChange inc R e j, hs, rfl⟩
  · have he := originalPantsAmbientPairParameter_step_zero inc R M U q htrace hsimple G hGtrace e heG j t
    refine ⟨(originalPantsAmbientSeamChange inc R e j).symm, ?_, ?_⟩
    · rw [← he]
      exact (originalPantsAmbientSeamChange inc R e j).map_source hs
    · simp [originalPantsAmbientSeamMap]

include hes heG in
theorem originalPantsAmbientSeamMap_left (s : Fin (3 * g - 3) × Fin 2)
    (t : AddCircle (1 : ℝ)) :
    ∀ᶠ z in 𝓝 (originalPantsAmbientPairParameter inc R M U q htrace hsimple G hGtrace s t).val,
      originalPantsAmbientSeamMap inc R e (finitePants_otherSide s)
        (originalPantsAmbientSeamMap inc R e s z) = z := by
  rcases s with ⟨j, c⟩
  have hc : c = 0 ∨ c = 1 := by omega
  have hs := originalPantsAmbientPairParameter_zero_source inc R M U q htrace hsimple G hGtrace e hes j t
  rcases hc with rfl | rfl
  · filter_upwards [(originalPantsAmbientSeamChange inc R e j).open_source.mem_nhds hs] with z hz
    simpa [originalPantsAmbientSeamMap, finitePants_otherSide] using
      (originalPantsAmbientSeamChange inc R e j).left_inv hz
  · have he := originalPantsAmbientPairParameter_step_zero inc R M U q htrace hsimple G hGtrace e heG j t
    have ht : (originalPantsAmbientPairParameter inc R M U q htrace hsimple G hGtrace (j, 1) t).val ∈
        (originalPantsAmbientSeamChange inc R e j).target := he ▸
      (originalPantsAmbientSeamChange inc R e j).map_source hs
    filter_upwards [(originalPantsAmbientSeamChange inc R e j).open_target.mem_nhds ht] with z hz
    simpa [originalPantsAmbientSeamMap, finitePants_otherSide] using
      (originalPantsAmbientSeamChange inc R e j).right_inv hz

/-- The actual full circle parameters remain jointly injective after
insertion into the original ambient disjoint union. -/
theorem originalPantsAmbientPairParameter_injective
    (hdis : ∀ a, Pairwise (fun i k : Fin 3 => Disjoint (range (q a i).curve) (range (q a k).curve))) :
    Function.Injective (fun p : (Fin (3 * g - 3) × Fin 2) × AddCircle (1 : ℝ) =>
      originalPantsAmbientPairParameter inc R M U q htrace hsimple G hGtrace p.1 p.2) := by
  let (a : Fin (2 * g - 2)) : T2Space (Y a) := (R a).t2Space
  exact finiteBoundaryTransportParameter_injective _ _
    (finitePants_pairEmbedding_injective inc (fun a => closure (U a))
      (fun a i => originalPantsCuffParameter (U a) (q a i) (htrace a i))
      (fun a i => originalPantsCuffParameter_injective _ _ _ (hsimple a i))
      (originalPantsCuffParameter_disjoint R M U q htrace hdis)
      (originalPantsCoreBoundaryMap inc R M U q htrace H))

end Actual

end LowDimensionalTopology.Geometry.Teichmuller
