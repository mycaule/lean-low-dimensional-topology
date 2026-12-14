/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsReconstruction

/-!
# The actual complement as the topological union of all open cut pieces

The entire original complement is homeomorphic to the topological disjoint
union of its actual open components. The maps in both directions retain the
original points. This supplies the space-level decomposition required by
additive invariants, independently of recognizing the pieces as pants.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (L : Set (Set X))

/-- The disjoint union of the complete actual original open-piece family
is homeomorphic to the original complement itself, by the identity on points. -/
def geodesicOpenCutHomeomorph (hL : L.Finite)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C) :
    (Σ P : {P : Set X // P ∈ geodesicComplementComponents L}, P.val) ≃ₜ ↥((⋃₀ L)ᶜ) := by
  let hsub (P : {P : Set X // P ∈ geodesicComplementComponents L}) : P.val ⊆ (⋃₀ L)ᶜ := by
    obtain ⟨x, _hx, hxP⟩ := P.property
    exact hxP ▸ connectedComponentIn_subset (⋃₀ L)ᶜ x
  let f (a : Σ P : {P : Set X // P ∈ geodesicComplementComponents L}, P.val) : ↥((⋃₀ L)ᶜ) :=
    ⟨a.2.val, hsub a.1 a.2.property⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨P, a⟩ ⟨Q, b⟩ hab
      have habX : a.val = b.val := congrArg Subtype.val hab
      have hPQ : P = Q := by
        apply Subtype.ext
        by_contra hn
        exact disjoint_left.mp (geodesicComplementComponents_pairwise_disjoint L P.property Q.property hn)
          a.property (habX.symm ▸ b.property)
      cases hPQ
      exact congrArg (Sigma.mk P) (Subtype.ext habX)
    · intro x
      let P : {P : Set X // P ∈ geodesicComplementComponents L} :=
        ⟨connectedComponentIn (⋃₀ L)ᶜ x.val, component_mem_geodesicComplementComponents L x.property⟩
      exact ⟨⟨P, x.val, mem_connectedComponentIn x.property⟩, Subtype.ext rfl⟩
  have hcont : Continuous f := continuous_sigma fun _P => continuous_subtype_val.subtype_mk _
  have hopen : IsOpenMap f := by
    apply isOpenMap_sigma.mpr
    intro P
    have hPopen := (M.geodesicComplement_open_pathConnected L hL hgeo P.val P.property).1
    exact (IsOpenEmbedding.inclusion (hsub P) (hPopen.preimage continuous_subtype_val)).isOpenMap
  exact (Equiv.ofBijective f hf).toHomeomorphOfContinuousOpen hcont hopen

/-- The disjoint-union identification preserves the unchanged original
point, rather than choosing replacement component coordinates. -/
theorem geodesicOpenCutHomeomorph_apply (hL : L.Finite)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C)
    (a : Σ P : {P : Set X // P ∈ geodesicComplementComponents L}, P.val) :
    (geodesicOpenCutHomeomorph M L hL hgeo a).val = a.2.val := rfl

end LowDimensionalTopology.Geometry.Surfaces
