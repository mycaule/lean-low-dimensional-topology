/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsAnalyticTargetTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicTransport

/-! An actual analytic ambient target change transports an entire
intrinsic FN pants record. The actual selected component, all cuff clocks,
complete intrinsic frontier census and literal projection are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius

set_option backward.isDefEq.respectTransparency false in
theorem OriginalFNIntrinsicPants.exists_actual_analytic_target_transport
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    {P : Set X} {global : Fin 3 → OriginalClosedGeodesic M}
    (D : OriginalFNIntrinsicPants M P global)
    (E : X ≃ₜ Y) (hE : RiemannAnalyticMap R.toRiemannAtlas S.toRiemannAtlas E)
    (target : Fin 3 → OriginalClosedGeodesic N)
    (hglobal : ∀ i, range (target i).curve = E '' range (global i).curve) :
    ∃ (T : OriginalFNIntrinsicPants N (E '' P) target)
      (F : D.Extension ≃ₜ T.Extension) (A : Matrix.SpecialLinearGroup (Fin 2) ℝ),
      (∀ u, T.model.halfPlaneCover (A • u) = F (D.model.halfPlaneCover u)) ∧
      RiemannAnalyticMap D.riemannSurface.toRiemannAtlas T.riemannSurface.toRiemannAtlas F ∧
      F '' D.kernel = T.kernel ∧ F '' closure D.kernel = closure T.kernel ∧
      (∀ x, T.projection (F x) = E (D.projection x)) ∧
      ∀ i t, (T.cuff i).curve t = F ((D.cuff i).curve t) := by
  obtain ⟨w, F, A, hglobalcover, hFcover, hFa, hK, hcl, hp⟩ :=
    M.exists_analytic_pantsExtension_transport N P D.seed E hE
  let B := pantsNielsenExtensionModel N (E '' P) w
  have hQ : IsHyperbolicPairOfPants N (E '' P) :=
    D.pants.map_covering_isometry E (hSLIsometry A) hglobalcover
  obtain ⟨U, hU⟩ := D.model.exists_analyticHomeomorph_realSL
    (pantsNielsenExtensionModel M P D.seed) (Homeomorph.refl D.Extension)
    (RiemannAnalyticMap.id D.riemannSurface.toRiemannAtlas)
  have hcover (u : ℍ) : B.halfPlaneCover ((A * U) • u) = F (D.model.halfPlaneCover u) := by
    rw [mul_smul]
    exact (hFcover (U • u)).trans (congrArg F (hU u))
  have hproj (x : D.Extension) : pantsNielsenExtensionProjection N (E '' P) w (F x) =
      E (D.projection x) := by
    refine (hp x).trans (congrArg E ?_)
    obtain ⟨u, rfl⟩ := mobiusDomainProjection_surjective
      (pantsNielsenExtensionDomain M P D.seed) x
    exact (D.projection_eq u).symm
  have hc (i : Fin 3) : ∃ c : OriginalClosedGeodesic B,
      Function.Injective (c.periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension N (E '' P) w) ∧
      (∀ t, c.curve t = F ((D.cuff i).curve t)) ∧
      range c.curve = F '' range (D.cuff i).curve := by
    obtain ⟨c, hcsimple, hcpoint, hctrace, _hclen⟩ :=
      (D.cuff i).exists_simple_image_of_covering_isometry (D.simple i) F
        (hSLIsometry (A * U)) hcover
    exact ⟨c, hcsimple, hcpoint, hctrace⟩
  choose c hc using hc
  have hdistinct : Function.Injective (fun i => range (c i).curve) := by
    intro i j hij
    apply D.distinct
    apply Set.image_injective.mpr F.injective
    rw [← (hc i).2.2, ← (hc j).2.2]
    exact hij
  have hcensus : range (fun i => range (c i).curve) =
      {V | ∃ x ∈ frontier (pantsNielsenKernel N (E '' P) w),
        connectedComponentIn (frontier (pantsNielsenKernel N (E '' P) w)) x = V} := by
    calc
      range (fun i => range (c i).curve) = range (fun i => F '' range (D.cuff i).curve) :=
        congrArg range (funext fun i => (hc i).2.2)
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
    (F.image _).trans (Homeomorph.setCongr (hc i).2.2.symm)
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
  exact ⟨T, F, A * U, hcover, hFa, hK, hcl, hproj, fun i t => (hc i).2.1 t⟩

end LowDimensionalTopology.Geometry.Teichmuller
