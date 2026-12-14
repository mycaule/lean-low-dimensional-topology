/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicHomeomorphicTransport

/-! Actual target intrinsic pants from the original source decomposition
and the geodesic traces already identified in the raw target. The target
pants property, intrinsic geodesic cuffs, all boundary labels, and the
whole topological transport are produced. No target pants certificate or
smoothness of the actual marking homeomorphism is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : ClosedRiemannSurface X} {S : ClosedRiemannSurface Y}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {N : HyperbolicSurfaceModel S.toRiemannSurface}
  {g : ℕ} {inc : OriginalFNCuffIncidence g}

/-- Matching the actual global cuff images preserves their genuine
simple-geodesic family property, using the source disjointness. -/
theorem OriginalFNRealization.actual_target_cuff_family
    (D : OriginalFNRealization M inc) (m : X ≃ₜ Y)
    (q : Fin (3 * g - 3) → OriginalClosedGeodesic N)
    (hsimple : ∀ j, Function.Injective ((q j).periodic.lift : AddCircle (1 : ℝ) → Y))
    (himage : ∀ j, m '' range (D.cuff j).curve = range (q j).curve) :
    IsSimpleGeodesicFamily N (range (fun j => range (q j).curve)) := by
  refine ⟨?_, ?_⟩
  · rintro A ⟨j, rfl⟩
    exact ⟨q j, hsimple j, rfl⟩
  · rintro A ⟨i, rfl⟩ B ⟨j, rfl⟩ hne
    dsimp only at hne
    have hdis := D.decomposing.pairwise_disjoint (mem_range_self i) (mem_range_self j)
      (fun h => hne (by rw [← himage i, ← himage j, h]))
    apply disjoint_left.mpr
    intro y hyi hyj
    dsimp only at hyi hyj
    rw [← himage i] at hyi
    rw [← himage j] at hyj
    obtain ⟨x, hx, hxy⟩ := hyi
    obtain ⟨z, hz, hzy⟩ := hyj
    have he : x = z := m.injective (hxy.trans hzy.symm)
    exact disjoint_left.mp hdis hx (he.symm ▸ hz)

/-- Every actual source component is a target hyperbolic pants once the
actual marking images of ALL original cuffs have been identified as the
specified target geodesics. The target pants topology is derived. -/
theorem OriginalFNRealization.actual_target_component_isPants
    (D : OriginalFNRealization M inc) (m : X ≃ₜ Y)
    (q : Fin (3 * g - 3) → OriginalClosedGeodesic N)
    (hsimple : ∀ j, Function.Injective ((q j).periodic.lift : AddCircle (1 : ℝ) → Y))
    (himage : ∀ j, m '' range (D.cuff j).curve = range (q j).curve)
    (a : Fin (2 * g - 2)) :
    IsHyperbolicPairOfPants N (m '' (D.component a).val) := by
  let L := range (fun i : Fin 3 => range (q (inc.copy.symm (a, i)).1).curve)
  have hglobal := OriginalFNRealization.actual_target_cuff_family D m q hsimple himage
  have hsub : L ⊆ range (fun j => range (q j).curve) := by
    rintro _ ⟨i, rfl⟩
    exact mem_range_self _
  have hlocal : IsSimpleGeodesicFamily N L := by
    refine ⟨?_, ?_⟩
    · rintro A ⟨i, rfl⟩
      exact ⟨q _, hsimple _, rfl⟩
    · intro A hA B hB hne
      exact hglobal.2 (hsub hA) (hsub hB) hne
  apply (D.pants a).pants.map_homeomorph_of_frontier_family N m L (finite_range _) hlocal
  rw [← m.image_frontier, (D.pants a).frontier_eq_iUnion_global_cuff, image_iUnion]
  simp only [himage, L, sUnion_range]

set_option backward.isDefEq.respectTransparency false in
/-- Produce the complete actual target intrinsic family and the whole
original topological maps. The already chosen source correction H is
independent of this construction and can be composed with these same F0
maps; no source correction is reselected here. -/
theorem OriginalFNRealization.exists_actual_target_intrinsic_pants
    (D : OriginalFNRealization M inc) (m : X ≃ₜ Y)
    (q : Fin (3 * g - 3) → OriginalClosedGeodesic N)
    (hsimple : ∀ j, Function.Injective ((q j).periodic.lift : AddCircle (1 : ℝ) → Y))
    (himage : ∀ j, m '' range (D.cuff j).curve = range (q j).curve) :
    ∃ (T : ∀ a : Fin (2 * g - 2), OriginalFNIntrinsicPants N (m '' (D.component a).val)
        (fun i => q (inc.copy.symm (a, i)).1))
      (F0 : ∀ a, (D.pants a).Extension ≃ₜ (T a).Extension),
      (∀ a, F0 a '' (D.pants a).kernel = (T a).kernel) ∧
      (∀ a, F0 a '' closure (D.pants a).kernel = closure (T a).kernel) ∧
      (∀ a x, (T a).projection (F0 a x) = m ((D.pants a).projection x)) ∧
      ∀ a i, F0 a '' range ((D.pants a).cuff i).curve = range ((T a).cuff i).curve := by
  have hex (a : Fin (2 * g - 2)) :=
    (D.pants a).exists_actual_homeomorphic_target_transport m
      (OriginalFNRealization.actual_target_component_isPants D m q hsimple himage a)
      (fun i => q (inc.copy.symm (a, i)).1) (fun i => (himage _).symm)
  choose T F0 hK hcl hproj hlabel using hex
  exact ⟨T, F0, hK, hcl, hproj, hlabel⟩

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
