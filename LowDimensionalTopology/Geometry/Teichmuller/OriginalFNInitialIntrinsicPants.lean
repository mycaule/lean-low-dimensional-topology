/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNRealizationAssembly
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsKernelCensus
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsCuffProjectionHomeomorph

/-! Construct the original intrinsic FN pants from its actual complete
three-cuff census and the actual projected global cuff traces. The extension,
seed, geodesic clocks and projection are retained literally. The homeomorphisms
of cuff copies follow from the genuine original cut projection.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (L : Set (Set X)) (hL : L.Finite)
    (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ r : OriginalClosedGeodesic M,
      Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range r.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P)

include hL hdis hgeo hP

/-- A prescribed global trace equal to the actual image of an intrinsic
cuff is identified by precisely the original extension projection. -/
theorem exists_original_cuff_projection_homeomorph_to_given
    (q : OriginalClosedGeodesic (pantsNielsenExtensionModel M P s))
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P s))
    (hqfront : range q.curve ⊆ frontier (pantsNielsenKernel M P s))
    (r : OriginalClosedGeodesic M)
    (himage : pantsNielsenExtensionProjection M P s '' range q.curve = range r.curve) :
    ∃ e : range q.curve ≃ₜ range r.curve,
      ∀ x : range q.curve, (e x).val = pantsNielsenExtensionProjection M P s x.val := by
  obtain ⟨r₀, e, _hr₀, _hr₀L, _hlen, he⟩ :=
    q.exists_original_cut_cuff_projection_homeomorph M L hL hdis hgeo P hP s hq hqfront
  have htrace : range r₀.curve = range r.curve := by
    rw [← himage]
    ext x
    constructor
    · intro hx
      let y := e.symm ⟨x, hx⟩
      refine ⟨y.val, y.property, ?_⟩
      exact (he y).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩))
    · rintro ⟨y, hy, rfl⟩
      rw [← he ⟨y, hy⟩]
      exact (e ⟨y, hy⟩).property
  exact ⟨e.trans (Homeomorph.setCongr htrace), he⟩

/-- Produce the entire original intrinsic FN record from actual pants and
an actual complete census of its own extension's cuffs. Only the actual
global image of each cuff specifies its target; no cuff-map certificate is
an input. The chosen seed, model, cuffs and projection are unchanged. -/
def OriginalFNIntrinsicPants.ofCompleteOriginalCuffs
    (hpants : IsHyperbolicPairOfPants M P)
    (q : Fin 3 → OriginalClosedGeodesic (pantsNielsenExtensionModel M P s))
    (hq : ∀ i, Function.Injective
      ((q i).periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension M P s))
    (hdistinct : Function.Injective (fun i => range (q i).curve))
    (hcensus : range (fun i => range (q i).curve) =
      {T : Set (PantsNielsenExtension M P s) | ∃ x ∈ frontier (pantsNielsenKernel M P s),
        connectedComponentIn (frontier (pantsNielsenKernel M P s)) x = T})
    (target : Fin 3 → OriginalClosedGeodesic M)
    (himage : ∀ i, pantsNielsenExtensionProjection M P s '' range (q i).curve = range (target i).curve) :
    OriginalFNIntrinsicPants M P target := by
  classical
  have hfront (i : Fin 3) : range (q i).curve ⊆ frontier (pantsNielsenKernel M P s) := by
    have hi : range (q i).curve ∈
        {T : Set (PantsNielsenExtension M P s) | ∃ x ∈ frontier (pantsNielsenKernel M P s),
          connectedComponentIn (frontier (pantsNielsenKernel M P s)) x = T} :=
      hcensus ▸ mem_range_self i
    obtain ⟨x, _hx, htrace⟩ := hi
    rw [← htrace]
    exact connectedComponentIn_subset _ _
  have he (i : Fin 3) := exists_original_cuff_projection_homeomorph_to_given
    M L hL hdis hgeo P hP s (q i) (hq i) (hfront i) (target i) (himage i)
  choose e he using he
  exact
    { pants := hpants
      seed := s
      model := pantsNielsenExtensionModel M P s
      cuff := q
      compact_kernel := pantsOriginalKernel_closure_isCompact M P s hpants
      simple := hq
      distinct := hdistinct
      frontier_census := hcensus
      projection := pantsNielsenExtensionProjection M P s
      projection_eq := fun _ => rfl
      cuffMap := e
      cuffMap_val := he }

end LowDimensionalTopology.Geometry.Teichmuller
