/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedPantsTopology
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsHomeomorphicTargetTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsKernelBoundary

/-! Produce the complete target intrinsic pants from a real ambient
homeomorphism and the actual target pants. The entire original extension
is transported topologically; the target cuffs are independently produced
as genuine simple original geodesics on its actual frontier components.
The prescribed boundary-copy labels and full projection square are retained.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

set_option backward.isDefEq.respectTransparency false in
/-- A genuine cuff-matching homeomorphism and the actual target pants
produce a complete target intrinsic FN pants. The new cuff clocks are
actual geodesic full periods, and their traces are exactly the same labelled
frontier copies transported from the source. No target intrinsic record,
closed-kernel map or cuff-copy correspondence is supplied as an input. -/
theorem OriginalFNIntrinsicPants.exists_actual_homeomorphic_target_transport
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    {P : Set X} {global : Fin 3 → OriginalClosedGeodesic M}
    (D : OriginalFNIntrinsicPants M P global) (E : X ≃ₜ Y)
    (hQ : IsHyperbolicPairOfPants N (E '' P))
    (target : Fin 3 → OriginalClosedGeodesic N)
    (hglobal : ∀ i, range (target i).curve = E '' range (global i).curve) :
    ∃ (T : OriginalFNIntrinsicPants N (E '' P) target) (F : D.Extension ≃ₜ T.Extension),
      F '' D.kernel = T.kernel ∧ F '' closure D.kernel = closure T.kernel ∧
      (∀ x, T.projection (F x) = E (D.projection x)) ∧
      ∀ i, F '' range (D.cuff i).curve = range (T.cuff i).curve := by
  obtain ⟨w, F, hK, hcl, hp⟩ :=
    M.exists_homeomorphic_pantsExtension_transport N P D.seed E
  let B := pantsNielsenExtensionModel N (E '' P) w
  have htarget : IsHyperbolicPairOfPants B (pantsNielsenKernel N (E '' P) w) :=
    pantsOriginalKernel_isHyperbolicPairOfPants N (E '' P) w hQ
  have hproj (x : D.Extension) : pantsNielsenExtensionProjection N (E '' P) w (F x) =
      E (D.projection x) :=
    (hp x).trans (congrArg E (D.projection_eq_canonical x).symm)
  have hc (i : Fin 3) : ∃ c : OriginalClosedGeodesic B,
      Function.Injective (c.periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension N (E '' P) w) ∧
      range c.curve = F '' range (D.cuff i).curve := by
    have hi : range (D.cuff i).curve ∈
        {V | ∃ x ∈ frontier D.kernel, connectedComponentIn (frontier D.kernel) x = V} :=
      D.frontier_census ▸ mem_range_self i
    have hh := mem_image_of_mem (fun V : Set D.Extension => F '' V) hi
    rw [frontier_component_census_image, hK] at hh
    obtain ⟨x, hx, hcomp⟩ := hh
    obtain ⟨c, hsimple, htrace⟩ := htarget.2.2.2 x hx
    exact ⟨c, hsimple, htrace.trans hcomp⟩
  choose c hc using hc
  have hdistinct : Function.Injective (fun i => range (c i).curve) := by
    intro i j hij
    apply D.distinct
    apply Set.image_injective.mpr F.injective
    rw [← (hc i).2, ← (hc j).2]
    exact hij
  have hcensus : range (fun i => range (c i).curve) =
      {V | ∃ x ∈ frontier (pantsNielsenKernel N (E '' P) w),
        connectedComponentIn (frontier (pantsNielsenKernel N (E '' P) w)) x = V} := by
    calc
      range (fun i => range (c i).curve) = range (fun i => F '' range (D.cuff i).curve) :=
        congrArg range (funext fun i => (hc i).2)
      _ = (fun V => F '' V) '' range (fun i => range (D.cuff i).curve) :=
        range_comp (fun V : Set D.Extension => F '' V) (fun i : Fin 3 => range (D.cuff i).curve)
      _ = (fun V => F '' V) ''
          {V | ∃ x ∈ frontier D.kernel, connectedComponentIn (frontier D.kernel) x = V} := by
        rw [D.frontier_census]
      _ = {V | ∃ x ∈ frontier (F '' D.kernel),
          connectedComponentIn (frontier (F '' D.kernel)) x = V} :=
        frontier_component_census_image F D.kernel
      _ = _ := by rw [hK]
  let G (i : Fin 3) : range (D.cuff i).curve ≃ₜ range (c i).curve :=
    (F.image _).trans (Homeomorph.setCongr (hc i).2.symm)
  let H (i : Fin 3) : range (global i).curve ≃ₜ range (target i).curve :=
    (E.image _).trans (Homeomorph.setCongr (hglobal i).symm)
  let cuffMap (i : Fin 3) : range (c i).curve ≃ₜ range (target i).curve :=
    (G i).symm.trans ((D.cuffMap i).trans (H i))
  have hmap (i : Fin 3) (x : range (c i).curve) :
      (cuffMap i x).val = pantsNielsenExtensionProjection N (E '' P) w x.val := by
    let y := (G i).symm x
    have hxy : F y.val = x.val := congrArg Subtype.val ((G i).apply_symm_apply x)
    calc
      (cuffMap i x).val = E ((D.cuffMap i y).val) := rfl
      _ = E (D.projection y.val) := congrArg E (D.cuffMap_val i y)
      _ = pantsNielsenExtensionProjection N (E '' P) w (F y.val) := (hproj y.val).symm
      _ = pantsNielsenExtensionProjection N (E '' P) w x.val := congrArg _ hxy
  let T : OriginalFNIntrinsicPants N (E '' P) target :=
    { pants := hQ
      seed := w
      model := B
      cuff := c
      compact_kernel := hcl ▸ D.compact_kernel.image F.continuous
      simple := fun i => (hc i).1
      distinct := hdistinct
      frontier_census := hcensus
      projection := pantsNielsenExtensionProjection N (E '' P) w
      projection_eq := fun u => rfl
      cuffMap := cuffMap
      cuffMap_val := hmap }
  exact ⟨T, F, hK, hcl, hproj, fun i => (hc i).2.symm⟩

end LowDimensionalTopology.Geometry.Teichmuller
