/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.External.TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree

/-! A degree-one homeomorphism preserves the actual local orientation at
every point. This is expressed by the genuine excision pullback of local
homology orientations, with no differentiability or local winding premise.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Auxiliary.Topology
open TauCeti

/-- Degree one for a proper homeomorphism is pointwise preservation of
the specified actual homological orientation. -/
theorem homologicalOrientation_comap_eq_of_degree_one
    {X E : Type} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [ConnectedSpace X]
    {n : ℕ} (o : HomologicalOrientation X E n) (hE : Module.finrank ℝ E = n)
    (f : X ≃ₜ X) (hdeg : o.degree o hE (ContinuousMap.ofClass f) = 1) :
    o.comap f.isOpenEmbedding = o := by
  ext x : 1
  apply (f.isOpenEmbedding.localOrientationEquiv x n).injective
  rw [HomologicalOrientation.localOrientationEquiv_comap_apply]
  apply Subtype.ext
  have hpre : (ContinuousMap.ofClass f) ⁻¹' {f x} = {x} := by
    ext y
    exact f.injective.eq_iff
  have hc : IsCompact ((ContinuousMap.ofClass f) ⁻¹' {f x}) := hpre ▸ isCompact_singleton
  have hmap := o.localHomologyMap_fundamentalClassOn_preimage_singleton o hE
    (ContinuousMap.ofClass f) hc
  rw [o.localDegree_eq_degree o hE hE f.isProperMap, hdeg, one_zsmul] at hmap
  have hmap' (A : Set X) (hAcompact : IsCompact A)
      (hA : (ContinuousMap.ofClass f) ⁻¹' {f x} = A) :
      TauCeti.localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.ofClass f)
        hA.subset n (o.fundamentalClassOn hE hAcompact) = (o (f x)).val := by
    subst A
    exact hmap
  have hm := hmap' {x} isCompact_singleton hpre
  rw [o.fundamentalClassOn_singleton] at hm
  rw [IsOpenEmbedding.coe_localOrientationEquiv, TauCeti.localHomologyIsoOfIsOpenEmbedding_hom]
  exact hm.symm

end LowDimensionalTopology.Geometry.Auxiliary.Topology
