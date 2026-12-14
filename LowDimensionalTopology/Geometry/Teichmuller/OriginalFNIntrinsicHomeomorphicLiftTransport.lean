/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicHomeomorphicTransport

/-! Retain one specified global disc lift and its specified target seed
while producing the complete original target intrinsic FN pants. The whole
quotient square is retained literally, so actual peripheral deck words
transported by that same lift can be used with the produced target cuffs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius

set_option backward.isDefEq.respectTransparency false in
/-- The actual specified disc lift produces the target intrinsic record
with exactly the specified seed and the same full quotient square. The
three actual geodesic cuffs, their simple full clocks, all labelled cuff
maps and the entire open and closed kernels are produced internally. -/
theorem OriginalFNIntrinsicPants.exists_actual_homeomorphic_target_transport_of_disc_lift
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    {P : Set X} {Q : Set Y} {global : Fin 3 → OriginalClosedGeodesic M}
    (D : OriginalFNIntrinsicPants M P global) (E : X ≃ₜ Y)
    (f : extendedUnitDisc ≃ₜ extendedUnitDisc)
    (hf : ∀ u, N.discCover (f u) = E (M.discCover u))
    (hPQ : E '' P = Q) (hQ : IsHyperbolicPairOfPants N Q)
    (w : N.discCover ⁻¹' Q) (hw : w.val = f D.seed.val)
    (target : Fin 3 → OriginalClosedGeodesic N)
    (hglobal : ∀ i, range (target i).curve = E '' range (global i).curve) :
    ∃ (T : OriginalFNIntrinsicPants N Q target) (F : D.Extension ≃ₜ T.Extension),
      T.seed = w ∧
      T.model = pantsNielsenExtensionModel N Q T.seed ∧
      (∀ u : extendedUnitDisc,
        F (mobiusDomainProjection (pantsNielsenExtensionDomain M P D.seed) u) =
          mobiusDomainProjection (pantsNielsenExtensionDomain N Q T.seed) (f u)) ∧
      F '' D.kernel = T.kernel ∧ F '' closure D.kernel = closure T.kernel ∧
      (∀ x, T.projection (F x) = E (D.projection x)) ∧
      ∀ i, F '' range (D.cuff i).curve = range (T.cuff i).curve := by
  have hmem (x : X) : E x ∈ Q ↔ x ∈ P := by
    rw [← hPQ]
    exact E.injective.mem_set_image
  have hfU : f '' (M.discCover ⁻¹' P) = N.discCover ⁻¹' Q := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      change N.discCover (f v) ∈ Q
      rw [hf]
      exact (hmem _).mpr hv
    · intro hu
      refine ⟨f.symm u, ?_, f.apply_symm_apply u⟩
      apply (hmem _).mp
      rw [← hf, f.apply_symm_apply]
      exact hu
  have hfC : f '' connectedComponentIn (M.discCover ⁻¹' P) D.seed.val =
      connectedComponentIn (N.discCover ⁻¹' Q) w.val := by
    have hh := f.image_connectedComponentIn D.seed.property
    rw [hfU, ← hw] at hh
    exact hh
  obtain ⟨F, hF, hK, hcl⟩ :=
    M.exists_crossModel_pantsExtension_homeomorph N P Q D.seed w E f hf hfC
  let B := pantsNielsenExtensionModel N Q w
  have htarget : IsHyperbolicPairOfPants B (pantsNielsenKernel N Q w) :=
    pantsOriginalKernel_isHyperbolicPairOfPants N Q w hQ
  have hproj (x : D.Extension) : pantsNielsenExtensionProjection N Q w (F x) =
      E (D.projection x) := by
    obtain ⟨u, rfl⟩ := mobiusDomainProjection_surjective (pantsNielsenExtensionDomain M P D.seed) x
    exact (congrArg (pantsNielsenExtensionProjection N Q w) (hF u)).trans
      ((hf u).trans (congrArg E (D.projection_eq u).symm))
  have hc (i : Fin 3) : ∃ c : OriginalClosedGeodesic B,
      Function.Injective (c.periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension N Q w) ∧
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
      {V | ∃ x ∈ frontier (pantsNielsenKernel N Q w),
        connectedComponentIn (frontier (pantsNielsenKernel N Q w)) x = V} := by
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
      (cuffMap i x).val = pantsNielsenExtensionProjection N Q w x.val := by
    let y := (G i).symm x
    have hxy : F y.val = x.val := congrArg Subtype.val ((G i).apply_symm_apply x)
    calc
      (cuffMap i x).val = E ((D.cuffMap i y).val) := rfl
      _ = E (D.projection y.val) := congrArg E (D.cuffMap_val i y)
      _ = pantsNielsenExtensionProjection N Q w (F y.val) := (hproj y.val).symm
      _ = pantsNielsenExtensionProjection N Q w x.val := congrArg _ hxy
  let T : OriginalFNIntrinsicPants N Q target :=
    { pants := hQ
      seed := w
      model := B
      cuff := c
      compact_kernel := hcl ▸ D.compact_kernel.image F.continuous
      simple := fun i => (hc i).1
      distinct := hdistinct
      frontier_census := hcensus
      projection := pantsNielsenExtensionProjection N Q w
      projection_eq := fun u => rfl
      cuffMap := cuffMap
      cuffMap_val := hmap }
  exact ⟨T, F, rfl, rfl, hF, hK, hcl, hproj, fun i => (hc i).2.symm⟩

end LowDimensionalTopology.Geometry.Teichmuller
