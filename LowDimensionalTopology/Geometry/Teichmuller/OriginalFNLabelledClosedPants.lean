/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Fuchsian.OriginalLabelledClosedPantsCore
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedPantsCompletion
public import LowDimensionalTopology.Statements.Teichmuller.OriginalFNTwistPhaseAnalytic

/-! The complete original FN realization supplies closed labelled pants
homeomorphisms on its literal own-kernel closures. Its actual decomposing
cut produces every source signature; all three given cuff labels are kept. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius Fuchsian

/-- Every original indexed pants closure is homeomorphic to the standard
closed planar pants, preserving each of its three literal cuff labels.
The same seed, kernel and full original cuff traces are retained. -/
theorem OriginalFNRealization.exists_labelled_closed_pants_ambient_embedding
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (a : Fin (2 * g - 2)) :
    ∃ (e : closure (D.pants a).kernel ≃ₜ pantsClosedPlanarRegion)
      (G : C((D.pants a).Extension, Mobius.ExtendedComplex)),
      Topology.IsEmbedding G ∧
      (∀ q : closure (D.pants a).kernel, G q.val = ((e q).val : Mobius.ExtendedComplex)) ∧
      ∀ (i : Fin 3) (q : closure (D.pants a).kernel),
        q.val ∈ range ((D.pants a).cuff i).curve ↔ (e q).val ∈ pantsModelBoundaryCircle i := by
  let P := D.pants a
  obtain ⟨hNE, hFG, hSig, hcore⟩ := D.decomposing.exists_three_cuff_signature
    R (Nat.succ_le_of_lt hg) hgenus (D.component a).val (D.component a).property P.seed
  have hcensus : range (fun i => range (P.cuff i).curve) =
      {T | ∃ x ∈ frontier (threeBoundaryOpenCore
          (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M (D.component a).val P.seed)) hNE),
        connectedComponentIn (frontier (threeBoundaryOpenCore
          (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M (D.component a).val P.seed)) hNE)) x = T} := by
    have hP := P.frontier_census
    change range (fun i => range (P.cuff i).curve) = {T | ∃ x ∈ frontier
      (pantsNielsenKernel M (D.component a).val P.seed),
      connectedComponentIn (frontier (pantsNielsenKernel M (D.component a).val P.seed)) x = T} at hP
    rwa [hcore] at hP
  have hclosed : closure P.kernel = threeBoundaryClosedCore
      (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M (D.component a).val P.seed)) hNE := by
    change closure (pantsNielsenKernel M (D.component a).val P.seed) = _
    rw [hcore]
    exact closure_threeBoundaryOpenCore _ hNE
  obtain ⟨f, G, hG, hpoint, hf⟩ := threeBoundaryClosedCore_exists_labelled_ambient_embedding hSig
    (fun i => range (P.cuff i).curve) P.distinct hcensus
  let e := (Homeomorph.setCongr hclosed).trans f
  exact ⟨e, G, hG, fun q => hpoint ((Homeomorph.setCongr hclosed) q),
    fun i q => hf i ((Homeomorph.setCongr hclosed) q)⟩

/-- Every original closed pants core has the original labelled standard
comparison, restricted from the actual ambient embedding. -/
theorem OriginalFNRealization.exists_labelled_closed_pants_homeomorph
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (a : Fin (2 * g - 2)) :
    ∃ e : closure (D.pants a).kernel ≃ₜ pantsClosedPlanarRegion,
      ∀ (i : Fin 3) (q : closure (D.pants a).kernel),
        q.val ∈ range ((D.pants a).cuff i).curve ↔ (e q).val ∈ pantsModelBoundaryCircle i := by
  obtain ⟨e, _G, _hG, _hpoint, he⟩ :=
    D.exists_labelled_closed_pants_ambient_embedding R hg hgenus a
  exact ⟨e, he⟩

/-- The same closed-core comparison preserves the complete actual boundary
sets with their original three labels. -/
theorem OriginalFNRealization.exists_labelled_closed_pants_homeomorph_images
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D : OriginalFNRealization M inc) (a : Fin (2 * g - 2)) :
    ∃ e : closure (D.pants a).kernel ≃ₜ pantsClosedPlanarRegion,
      ∀ i : Fin 3,
        e '' {q : closure (D.pants a).kernel | q.val ∈ range ((D.pants a).cuff i).curve} =
          {z : pantsClosedPlanarRegion | z.val ∈ pantsModelBoundaryCircle i} := by
  obtain ⟨e, he⟩ := D.exists_labelled_closed_pants_homeomorph R hg hgenus a
  refine ⟨e, fun i => ?_⟩
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (he i q).mp hq
  · intro hz
    change z.val ∈ pantsModelBoundaryCircle i at hz
    refine ⟨e.symm z, (he i (e.symm z)).mpr ?_, e.apply_symm_apply z⟩
    rw [e.apply_symm_apply]
    exact hz

end LowDimensionalTopology.Geometry.Teichmuller
