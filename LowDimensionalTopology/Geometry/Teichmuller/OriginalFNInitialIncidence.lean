/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNInitialIntrinsicPants
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsIndexedIncidence

/-! The actual initial cuff incidence and intrinsic FN pants. Every
global cuff has its two genuine completed copies, including self-gluing.
The three actual own-kernel geodesics and their exact projection maps are
produced from the original pants; no initial FN realization is supplied.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

/-- Produce the actual two-copy cuff incidence and the complete intrinsic
FN pants from a simple original cuff family and all its actual pants
components. The global cuff clocks and component enumeration are retained.
No seam, boundary-copy, projection-homeomorphism or FN-record hypothesis
is an input. -/
theorem exists_original_fn_incidence_and_intrinsic_pants
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    (M : HyperbolicSurfaceModel R.toRiemannSurface) {g : ℕ}
    (global : Fin (3 * g - 3) → OriginalClosedGeodesic M)
    (hdistinct : Function.Injective (fun j => range (global j).curve))
    (hfamily : IsSimpleGeodesicFamily M (range (fun j => range (global j).curve)))
    (component : Fin (2 * g - 2) ≃
      {C : Set X // C ∈ geodesicComplementComponents (range (fun j => range (global j).curve))})
    (hpants : ∀ C ∈ geodesicComplementComponents (range (fun j => range (global j).curve)),
      IsHyperbolicPairOfPants M C) :
    ∃ inc : OriginalFNCuffIncidence g,
      Nonempty (∀ a, OriginalFNIntrinsicPants M (component a).val
        (fun i => global (inc.copy.symm (a, i)).1)) := by
  classical
  let := R.t2Space
  let := R.compactSpace
  let L := range (fun j => range (global j).curve)
  have hL : L.Finite := finite_range _
  have hgeo : ∀ C ∈ L, ∃ r : OriginalClosedGeodesic M,
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range r.curve = C := hfamily.1
  have hgeo' : ∀ C ∈ L, ∃ r : OriginalClosedGeodesic M, range r.curve = C := by
    intro C hC
    obtain ⟨r, _hr, htrace⟩ := hgeo C hC
    exact ⟨r, htrace⟩
  have hseed (C : {C : Set X // C ∈ geodesicComplementComponents L}) :
      Nonempty (M.discCover ⁻¹' C.val) := by
    obtain ⟨x, hx⟩ := (M.geodesicComplement_open_pathConnected L hL hgeo' C.val C.property).2.nonempty
    obtain ⟨u, rfl⟩ := M.discCover_surjective x
    exact ⟨⟨u, hx⟩⟩
  let seed (C : {C : Set X // C ∈ geodesicComplementComponents L}) := Classical.choice (hseed C)
  let W (C : {C : Set X // C ∈ geodesicComplementComponents L}) :=
    M.geodesicComplementCutCompletion L hL hgeo' C.val C.property (seed C)
  have hcompact (C : {C : Set X // C ∈ geodesicComplementComponents L}) : IsCompact (closure C.val) :=
    isClosed_closure.isCompact
  have hcuffs (a : Fin (2 * g - 2)) := pantsOriginalKernel_exists_three_cuffs
    M (component a).val (seed (component a)) (hpants _ (component a).property)
  choose cuff hsimple hcuffDistinct hcensus using hcuffs
  let globalIndex : Fin (3 * g - 3) ≃ L := Equiv.ofBijective
    (fun j => ⟨range (global j).curve, mem_range_self j⟩)
    ⟨fun i j h => hdistinct (congrArg Subtype.val h), by
      rintro ⟨C, j, hj⟩
      exact ⟨j, Subtype.ext hj⟩⟩
  let E := indexedGeodesicCuffCopyEquiv M L seed W hL hfamily.2 hgeo hcompact
    component cuff hcuffDistinct hcensus
  let copy : (Fin (3 * g - 3) × Fin 2) ≃ (Fin (2 * g - 2) × Fin 3) :=
    (Equiv.prodCongr globalIndex (Equiv.refl (Fin 2))).trans E
  let inc : OriginalFNCuffIncidence g :=
    { copy := copy
      other := fun s => if (copy s).2 = 0 then 1 else 0
      other_ne := by
        intro s
        by_cases h : (copy s).2 = 0
        · simp [h]
        · simpa [h] using Ne.symm h }
  let label := indexedGeodesicCuffLabel M L seed W hL hfamily.2 hgeo hcompact
    component cuff hcuffDistinct hcensus
  have hlabel (p : Fin (2 * g - 2) × Fin 3) : label p = globalIndex (copy.symm p).1 := by
    have h := indexedGeodesicCuffLabel_copy M L seed W hL hfamily.2 hgeo hcompact
      component cuff hcuffDistinct hcensus (globalIndex (copy.symm p).1) (copy.symm p).2
    change label (copy (copy.symm p)) = globalIndex (copy.symm p).1 at h
    rwa [copy.apply_symm_apply] at h
  have himage (a : Fin (2 * g - 2)) (i : Fin 3) :
      pantsNielsenExtensionProjection M (component a).val (seed (component a)) '' range (cuff a i).curve =
        range (global (inc.copy.symm (a, i)).1).curve := by
    have hp := indexedGeodesicCuffLabel_projection_image M L seed W hL hfamily.2 hgeo hcompact
      component cuff hcuffDistinct hcensus (a, i)
    exact hp.trans (congrArg Subtype.val (hlabel (a, i)))
  refine ⟨inc, ⟨fun a => ?_⟩⟩
  exact OriginalFNIntrinsicPants.ofCompleteOriginalCuffs M L hL hfamily.2 hgeo
    (component a).val (component a).property (seed (component a))
    (hpants _ (component a).property) (cuff a) (hsimple a) (hcuffDistinct a) (hcensus a)
    (fun i => global (inc.copy.symm (a, i)).1) (himage a)

/-- A genuine decomposing family whose actual components are pants has a
complete original FN realization. Its actual incidence and all shortest
orthogonal seams are outputs, and its global cuff clocks are unchanged. -/
theorem exists_original_fn_realization_of_actual_pants
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    (M : HyperbolicSurfaceModel R.toRiemannSurface) {g : ℕ}
    (global : Fin (3 * g - 3) → OriginalClosedGeodesic M)
    (hsimple : ∀ j, Function.Injective ((global j).periodic.lift : AddCircle (1 : ℝ) → X))
    (hdistinct : Function.Injective (fun j => range (global j).curve))
    (hdecomposing : IsGeodesicDecomposingSystem M (range (fun j => range (global j).curve)))
    (component : Fin (2 * g - 2) ≃
      {C : Set X // C ∈ geodesicComplementComponents (range (fun j => range (global j).curve))})
    (hpants : ∀ C ∈ geodesicComplementComponents (range (fun j => range (global j).curve)),
      IsHyperbolicPairOfPants M C) :
    ∃ (inc : OriginalFNCuffIncidence g) (D : OriginalFNRealization M inc),
      D.cuff = global ∧ ∀ a, (D.component a).val = (component a).val := by
  obtain ⟨inc, ⟨pants⟩⟩ := exists_original_fn_incidence_and_intrinsic_pants M global hdistinct
    hdecomposing.1 component hpants
  exact ⟨inc, OriginalFNRealization.ofIntrinsicPants inc global hsimple hdistinct hdecomposing component pants,
    rfl, fun _ => rfl⟩

end LowDimensionalTopology.Geometry.Teichmuller
