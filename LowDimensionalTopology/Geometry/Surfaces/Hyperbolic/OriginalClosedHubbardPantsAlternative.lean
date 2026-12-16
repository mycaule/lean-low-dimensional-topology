/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedPantsCompletion
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardConvexCutCompletion
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardConvexCutCompletion
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardCutInclusion
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardCutInclusion

/-! # The actual Hubbard pants alternative of every closed maximal-cut piece

Use the literal closed-lift quotient, its exact original stabilizer, and
the canonical complete metric already constructed from original path lengths.
The entire closed and open carriers are the same group's genuine cores.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian Teichmuller
open LowDimensionalTopology.Geometry.Teichmuller

set_option backward.isDefEq.respectTransparency false in
/-- Every actual piece of a closed maximal cut has a genuine completion
satisfying the entire original Hubbard pants alternative, with its exact
stabilizer, relative closed lift, projection and full length infimum. -/
theorem IsGeodesicDecomposingSystem.exists_hubbardPantsCompletion
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) {g : ℕ}
    (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {L : Set (Set X)}
    (hL : IsGeodesicDecomposingSystem M L)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P) :
    ∃ W : HubbardCutCompletion M P s, HubbardPantsAlternative W := by
  let := R.compactSpace
  have hfinite := original_simpleGeodesicFamily_finite R hg hgenus hL.1
  have hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M, range q.curve = C := by
    intro C hC
    obtain ⟨q, _hq, htrace⟩ := hL.exists_geodesic hC
    exact ⟨q, htrace⟩
  obtain ⟨hopen, hconn⟩ := M.geodesicComplement_open_pathConnected L hfinite hgeo P hP
  obtain ⟨hNE, hFG, hSig, hcore⟩ := hL.exists_three_cuff_signature R hg hgenus P hP s
  let N := pantsNielsenExtensionModel M P s
  let D := hubbardCutDiscGroup M P s
  have hclosedLift : hubbardClosedLift M P s =
      closure (fuchsianNielsenCore D hNE) :=
    M.geodesicComplement_closedLift_eq_closedCore L hfinite P hP s hL.pairwise_disjoint
      (fun _ hC => hL.exists_geodesic hC) isClosed_closure.isCompact hNE
  have hcl : closure (pantsNielsenKernel M P s) = threeBoundaryClosedCore D hNE := by
    calc
      _ = N.discCover '' hubbardClosedLift M P s :=
        (pantsNielsenExtensionModel_image_closure_component M P s).symm
      _ = N.discCover '' closure (fuchsianNielsenCore D hNE) :=
        congrArg (fun C : Set extendedUnitDisc => N.discCover '' C) hclosedLift
      _ = _ := rfl
  let W := M.geodesicComplementCutCompletion L hfinite hgeo P hP s
  let F := hubbardCutClosedKernelHomeomorph M P s
  let e : HubbardCut M P s ≃ₜ threeBoundaryClosedCore D hNE :=
    F.trans (Homeomorph.setCongr hcl)
  refine ⟨W, hNE, hFG, 0, 3, rfl, hSig, ?_, e, ?_, ?_, ?_⟩
  · exact congrArg (fun C : Set extendedUnitDisc => Subtype.val '' C) hclosedLift
  · intro w
    exact hubbardCutClosedKernelHomeomorph_projection M P s w
  · let Nm := hubbardCutQuotientModel M P s
    have hconv := M.geodesicComplement_kernel_preimage_hConvex L hgeo P hP s
    have hc : HConvex (Nm.halfPlaneCover ⁻¹' threeBoundaryClosedCore D hNE) := by
      change HConvex (N.halfPlaneCover ⁻¹' threeBoundaryClosedCore D hNE)
      rw [← hcl, N.halfPlaneCover_covering.isOpenMap.preimage_closure_eq_closure_preimage
        N.halfPlaneCover_covering.continuous]
      exact hconv.closure
    intro a b
    rw [Nm.hubbardPieceLengthInf_eq_distance_of_hConvex_preimage _ hc]
    have hd : Nm.distance (e a).val (e b).val = N.distance (e a).val (e b).val :=
      N.distance_eq_of_injective_cover_square Nm id Function.injective_id
        (fun _ => rfl) (e a).val (e b).val
    rw [hd]
    let := W.metric
    rw [edist_dist]
    rfl
  · have he (a : P) : (e (W.inclusion a)).val =
        (openLiftKernelHomeomorph M P s hopen hconn a).val := by
      change (F (F.symm _)).val = _
      rw [F.apply_symm_apply]
      rfl
    ext x
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      change (e (W.inclusion a)).val ∈ threeBoundaryOpenCore D hNE
      rw [he, ← hcore]
      exact (openLiftKernelHomeomorph M P s hopen hconn a).property
    · intro hx
      have hxK : x.val ∈ pantsNielsenKernel M P s := hcore.symm ▸ hx
      let a := (openLiftKernelHomeomorph M P s hopen hconn).symm ⟨x.val, hxK⟩
      refine ⟨W.inclusion a, mem_range_self a, ?_⟩
      apply Subtype.ext
      rw [he]
      exact congrArg Subtype.val
        ((openLiftKernelHomeomorph M P s hopen hconn).apply_symm_apply _)

end LowDimensionalTopology.Geometry.Surfaces
