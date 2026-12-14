/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedComponent
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedKernelMap
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicIdentityComparison
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicProjectionUniqueness
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsHomotopicExtension

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

theorem OriginalFNIntrinsicPants.exists_identity_comparison_of_component_eq
    {Y : Type} [TopologicalSpace Y] {S : RiemannSurface Y}
    {N P : HyperbolicSurfaceModel S} {C Q : Set Y}
    {cn : Fin 3 → OriginalClosedGeodesic N} {cp : Fin 3 → OriginalClosedGeodesic P}
    (D : OriginalFNIntrinsicPants N C cn) (E : OriginalFNIntrinsicPants P Q cp)
    (hC : C = Q) :
    ∃ A : D.Extension ≃ₜ E.Extension,
      RiemannAnalyticMap D.riemannSurface.toRiemannAtlas E.riemannSurface.toRiemannAtlas A ∧
      (∀ x, E.projection (A x) = D.projection x) ∧
      A '' D.kernel = E.kernel ∧ A '' closure D.kernel = closure E.kernel ∧
      ∃ B : Matrix.SpecialLinearGroup (Fin 2) ℝ,
        (∀ u, E.model.halfPlaneCover (B • u) = A (D.model.halfPlaneCover u)) ∧
        ∀ x y, E.model.distance (A x) (A y) = D.model.distance x y := by
  subst Q
  exact D.exists_same_component_identity_comparison E

namespace OriginalFNMarkedTransport
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
  {D₀ : OriginalFNRealization M inc} {m : MarkedRiemannSurface.{0,0} R}
  {N P : HyperbolicSurfaceModel m.surface.toRiemannSurface}
  {D : OriginalFNRealization N inc} {E : OriginalFNRealization P inc}

/-- The actual composed closed correspondence retains its natural ambient
square, without asserting that either original marking map is an isometry. -/
theorem composed_closure_projection
    (t : OriginalFNMarkedTransport D₀ m D) (u : OriginalFNMarkedTransport D₀ m E)
    (a : Fin (2 * g - 2)) (x : closure (D.pants a).kernel) :
    (E.pants a).projection
        ((u.closureMap a) ((t.closureMap a).symm x)).val =
      u.map (t.map.symm ((D.pants a).projection x.val)) := by
  rw [u.closure_projection]
  apply congrArg u.map
  apply t.map.injective
  rw [t.map.apply_symm_apply]
  have hx := t.closure_projection a ((t.closureMap a).symm x)
  rw [(t.closureMap a).apply_symm_apply] at hx
  exact hx.symm

/-- The same actual composed closed correspondence sends every interior
point to the target interior, using only the original full-record fields. -/
theorem composed_closure_mem_kernel
    (t : OriginalFNMarkedTransport D₀ m D) (u : OriginalFNMarkedTransport D₀ m E)
    (a : Fin (2 * g - 2)) (x : closure (D.pants a).kernel)
    (hx : x.val ∈ (D.pants a).kernel) :
    ((u.closureMap a) ((t.closureMap a).symm x)).val ∈ (E.pants a).kernel := by
  have hm : x ∈ (t.closureMap a) ''
      {y : closure (D₀.pants a).kernel | y.val ∈ (D₀.pants a).kernel} := by
    rw [t.closureMap_image_kernel]
    exact hx
  obtain ⟨y, hy, he⟩ := hm
  have hyx : y = (t.closureMap a).symm x := by
    apply (t.closureMap a).injective
    exact he.trans ((t.closureMap a).apply_symm_apply x).symm
  have hy' : ((t.closureMap a).symm x).val ∈ (D₀.pants a).kernel := hyx ▸ hy
  have hm' : (u.closureMap a) ((t.closureMap a).symm x) ∈ (u.closureMap a) ''
      {y : closure (D₀.pants a).kernel | y.val ∈ (D₀.pants a).kernel} :=
    mem_image_of_mem (u.closureMap a) hy'
  rw [u.closureMap_image_kernel] at hm'
  exact hm'

/-- The genuine identity comparison after a genuine homotopy lift agrees
with the original closed marking correspondence, by actual dense-kernel
projection uniqueness. Boundary projection injectivity is not used. -/
theorem composed_closure_eq_identity_after_lift
    (t : OriginalFNMarkedTransport D₀ m D) (u : OriginalFNMarkedTransport D₀ m E)
    (a : Fin (2 * g - 2))
    (A : (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hA : ∀ x, (E.pants a).projection (A x) = (D.pants a).projection x)
    (hAK : A '' (D.pants a).kernel = (E.pants a).kernel)
    (F : (D.pants a).Extension ≃ₜ (D.pants a).Extension)
    (hF : ∀ x, (D.pants a).projection (F x) =
      u.map (t.map.symm ((D.pants a).projection x)))
    (hFK : F '' (D.pants a).kernel = (D.pants a).kernel)
    (x : closure (D.pants a).kernel) :
    A (F x.val) = ((u.closureMap a) ((t.closureMap a).symm x)).val := by
  let f : C(closure (D.pants a).kernel, (E.pants a).Extension) :=
    ⟨fun x => A (F x.val), A.continuous.comp (F.continuous.comp continuous_subtype_val)⟩
  let k : C(closure (D.pants a).kernel, (E.pants a).Extension) :=
    ⟨fun x => ((u.closureMap a) ((t.closureMap a).symm x)).val,
      continuous_subtype_val.comp ((u.closureMap a).continuous.comp (t.closureMap a).symm.continuous)⟩
  have heq : f = k := (D.pants a).closedKernel_maps_eq_of_projection (E.pants a) f k
    (fun x hx => by
      change A (F x.val) ∈ (E.pants a).kernel
      exact hAK.subset (mem_image_of_mem A (hFK.subset (mem_image_of_mem F hx))))
    (fun x hx => t.composed_closure_mem_kernel u a x hx)
    (fun x _hx => by
      change (E.pants a).projection (A (F x.val)) =
        (E.pants a).projection ((u.closureMap a) ((t.closureMap a).symm x)).val
      rw [hA, hF]
      exact (t.composed_closure_projection u a x).symm)
  exact congrArg (fun f => f x) heq

/-- The original labeled closed-copy correspondence now equals the actual
identity comparison after the constructed lift. Thus its full cuff images,
including two self-glued copies with the same ambient trace, are retained. -/
theorem composed_cuff_image_identity_after_lift
    (t : OriginalFNMarkedTransport D₀ m D) (u : OriginalFNMarkedTransport D₀ m E)
    (a : Fin (2 * g - 2))
    (A : (D.pants a).Extension ≃ₜ (E.pants a).Extension)
    (hA : ∀ x, (E.pants a).projection (A x) = (D.pants a).projection x)
    (hAK : A '' (D.pants a).kernel = (E.pants a).kernel)
    (F : (D.pants a).Extension ≃ₜ (D.pants a).Extension)
    (hF : ∀ x, (D.pants a).projection (F x) =
      u.map (t.map.symm ((D.pants a).projection x)))
    (hFK : F '' (D.pants a).kernel = (D.pants a).kernel) (i : Fin 3) :
    A '' (F '' range ((D.pants a).cuff i).curve) = range ((E.pants a).cuff i).curve := by
  let SD : Set (closure (D.pants a).kernel) := {x | x.val ∈ range ((D.pants a).cuff i).curve}
  let SE : Set (closure (E.pants a).kernel) := {x | x.val ∈ range ((E.pants a).cuff i).curve}
  let S₀ : Set (closure (D₀.pants a).kernel) := {x | x.val ∈ range ((D₀.pants a).cuff i).curve}
  have hlabel : (fun x => (u.closureMap a) ((t.closureMap a).symm x)) '' SD = SE := by
    calc
      (fun x => (u.closureMap a) ((t.closureMap a).symm x)) '' SD =
          (u.closureMap a) '' ((t.closureMap a).symm '' SD) := (image_image _ _ _).symm
      _ = (u.closureMap a) '' S₀ := by
        congr 1
        calc
          (t.closureMap a).symm '' SD =
              (t.closureMap a).symm '' ((t.closureMap a) '' S₀) :=
            congrArg (fun V => (t.closureMap a).symm '' V) (t.closure_cuff a i).symm
          _ = S₀ := by
            rw [image_image]
            simp only [(t.closureMap a).symm_apply_apply, image_id']
      _ = SE := u.closure_cuff a i
  have hDcl {x} (hx : x ∈ range ((D.pants a).cuff i).curve) : x ∈ closure (D.pants a).kernel :=
    frontier_subset_closure (by
      rw [(D.pants a).frontier_eq_iUnion_cuff]
      exact mem_iUnion.mpr ⟨i, hx⟩)
  have hEcl {x} (hx : x ∈ range ((E.pants a).cuff i).curve) : x ∈ closure (E.pants a).kernel :=
    frontier_subset_closure (by
      rw [(E.pants a).frontier_eq_iUnion_cuff]
      exact mem_iUnion.mpr ⟨i, hx⟩)
  ext x
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    let zc : closure (D.pants a).kernel := ⟨z, hDcl hz⟩
    have hm : (u.closureMap a) ((t.closureMap a).symm zc) ∈ SE := by
      rw [← hlabel]
      exact ⟨zc, hz, rfl⟩
    rw [t.composed_closure_eq_identity_after_lift u a A hA hAK F hF hFK zc]
    exact hm
  · intro hx
    let xc : closure (E.pants a).kernel := ⟨x, hEcl hx⟩
    have hm : xc ∈ (fun z => (u.closureMap a) ((t.closureMap a).symm z)) '' SD := by
      rw [hlabel]
      exact hx
    obtain ⟨z, hz, he⟩ := hm
    refine ⟨F z.val, ⟨z.val, hz, rfl⟩, ?_⟩
    exact (t.composed_closure_eq_identity_after_lift u a A hA hAK F hF hFK z).trans
      (congrArg Subtype.val he)

end OriginalFNMarkedTransport
end LowDimensionalTopology.Geometry.Teichmuller
