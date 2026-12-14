/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMirrorPantsTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCuffPermutationIsometry
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsIsometricTransport
/-! Construct the actual transported intrinsic FN pants record. All three
original cuff clocks, complete frontier census, cuff homeomorphisms and
literal projection are built from the real covering isometry. The mirror
consumer supplies its own target pants, seed and antianalytic quotient map
from the actual original mirror comparison. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Mobius
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : RiemannSurface X} {S : RiemannSurface Y}
  {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
  {P : Set X} {Q : Set Y} {global : Fin 3 → OriginalClosedGeodesic M}

set_option backward.isDefEq.respectTransparency false in
theorem OriginalFNIntrinsicPants.exists_actual_antianalytic_transport
    (D : OriginalFNIntrinsicPants M P global)
    (target : Fin 3 → OriginalClosedGeodesic N) (perm : Equiv.Perm (Fin 3))
    (E : X ≃ₜ Y) (hQ : IsHyperbolicPairOfPants N Q) (w : N.discCover ⁻¹' Q)
    (F : D.Extension ≃ₜ PantsNielsenExtension N Q w) (ι : ℍ ≃ᵢ ℍ)
    (hcover : ∀ u, (pantsNielsenExtensionModel N Q w).halfPlaneCover (ι u) =
      F (D.model.halfPlaneCover u))
    (hanti : RiemannAntianalyticMap D.riemannSurface.toRiemannAtlas
      (pantsNielsenExtensionRiemannSurface N Q w).toRiemannAtlas F)
    (hK : F '' D.kernel = pantsNielsenKernel N Q w)
    (hproj : ∀ x, pantsNielsenExtensionProjection N Q w (F x) = E (D.projection x))
    (hglobal : ∀ i, range (target i).curve = E '' range (global (perm i)).curve) :
    ∃ (T : OriginalFNIntrinsicPants N Q target) (e : D.Extension ≃ₜ T.Extension),
      (∀ u, T.model.halfPlaneCover (ι u) = e (D.model.halfPlaneCover u)) ∧
      RiemannAntianalyticMap D.riemannSurface.toRiemannAtlas T.riemannSurface.toRiemannAtlas e ∧
      e '' D.kernel = T.kernel ∧ e '' closure D.kernel = closure T.kernel ∧
      (∀ x, T.projection (e x) = E (D.projection x)) ∧
      ∀ i t, (T.cuff i).curve t = e ((D.cuff (perm i)).curve t) := by
  let B := pantsNielsenExtensionModel N Q w
  have hb (i : Fin 3) : ∃ b : OriginalClosedGeodesic B,
      Function.Injective (b.periodic.lift : AddCircle (1 : ℝ) → PantsNielsenExtension N Q w) ∧
      (∀ t, b.curve t = F ((D.cuff (perm i)).curve t)) ∧
      range b.curve = F '' range (D.cuff (perm i)).curve := by
    obtain ⟨b, hsimple, hpoint, htrace, _hlen⟩ :=
      (D.cuff (perm i)).exists_simple_image_of_covering_isometry
        (D.simple (perm i)) F ι hcover
    exact ⟨b, hsimple, hpoint, htrace⟩
  choose b hb using hb
  have hdistinct : Function.Injective (fun i => range (b i).curve) := by
    intro i j hij
    apply perm.injective
    apply D.distinct
    apply Set.image_injective.mpr F.injective
    rw [← (hb i).2.2, ← (hb j).2.2]
    exact hij
  have hpermall : range (fun i => range (D.cuff (perm i)).curve) =
      range (fun i => range (D.cuff i).curve) := by
    ext A
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨perm i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨perm.symm i, by simp only [perm.apply_symm_apply]⟩
  have hcensus : range (fun i => range (b i).curve) =
      {A | ∃ x ∈ frontier (pantsNielsenKernel N Q w),
        connectedComponentIn (frontier (pantsNielsenKernel N Q w)) x = A} := by
    calc
      range (fun i => range (b i).curve) =
          range (fun i => F '' range (D.cuff (perm i)).curve) :=
        congrArg range (funext fun i => (hb i).2.2)
      _ = (fun A => F '' A) '' range (fun i => range (D.cuff (perm i)).curve) :=
        range_comp (fun A : Set D.Extension => F '' A)
          (fun i : Fin 3 => range (D.cuff (perm i)).curve)
      _ = (fun A => F '' A) ''
          {A | ∃ x ∈ frontier D.kernel, connectedComponentIn (frontier D.kernel) x = A} := by
        rw [hpermall, D.frontier_census]
      _ = {A | ∃ x ∈ frontier (F '' D.kernel),
          connectedComponentIn (frontier (F '' D.kernel)) x = A} :=
        frontier_component_census_image F D.kernel
      _ = _ := by rw [hK]
  let G (i : Fin 3) : range (D.cuff (perm i)).curve ≃ₜ range (b i).curve :=
    (F.image _).trans (Homeomorph.setCongr (hb i).2.2.symm)
  let H (i : Fin 3) : range (global (perm i)).curve ≃ₜ range (target i).curve :=
    (E.image _).trans (Homeomorph.setCongr (hglobal i).symm)
  let cuffMap (i : Fin 3) : range (b i).curve ≃ₜ range (target i).curve :=
    (G i).symm.trans ((D.cuffMap (perm i)).trans (H i))
  have hmap (i : Fin 3) (x : range (b i).curve) :
      (cuffMap i x).val = pantsNielsenExtensionProjection N Q w x.val := by
    let y := (G i).symm x
    have hxy : F y.val = x.val := congrArg Subtype.val ((G i).apply_symm_apply x)
    calc
      (cuffMap i x).val = E ((D.cuffMap (perm i) y).val) := rfl
      _ = E (D.projection y.val) := congrArg E (D.cuffMap_val (perm i) y)
      _ = pantsNielsenExtensionProjection N Q w (F y.val) := (hproj y.val).symm
      _ = pantsNielsenExtensionProjection N Q w x.val := congrArg _ hxy
  have hcl : F '' closure D.kernel = closure (pantsNielsenKernel N Q w) := by
    rw [F.image_closure, hK]
  let T : OriginalFNIntrinsicPants N Q target :=
    { pants := hQ
      seed := w
      model := B
      cuff := b
      compact_kernel := hcl ▸ D.compact_kernel.image F.continuous
      simple := fun i => (hb i).1
      distinct := hdistinct
      frontier_census := hcensus
      projection := pantsNielsenExtensionProjection N Q w
      projection_eq := fun u => rfl
      cuffMap := cuffMap
      cuffMap_val := hmap }
  refine ⟨T, F, hcover, hanti, hK, hcl, hproj, ?_⟩
  intro i t
  exact (hb i).2.1 t

end LowDimensionalTopology.Geometry.Teichmuller

namespace LowDimensionalTopology.Geometry.Teichmuller.GeneralQC
open Surfaces Hyperbolic Mobius

set_option backward.isDefEq.respectTransparency false in
theorem OriginalFNIntrinsicPants.exists_actual_mirror_transport
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (N : HyperbolicSurfaceModel
      (originalMirrorNative R.toSourceClosedRS).toRiemannSurface)
    {P : Set X} {global : Fin 3 → OriginalClosedGeodesic M}
    (D : OriginalFNIntrinsicPants M P global)
    (target : Fin 3 → OriginalClosedGeodesic N) (perm : Equiv.Perm (Fin 3))
    (hglobal : ∀ i, range (target i).curve = range (global (perm i)).curve) :
    ∃ (T : OriginalFNIntrinsicPants N P target)
      (F : D.Extension ≃ₜ T.Extension) (ι : ℍ ≃ᵢ ℍ),
      (∀ u, T.model.halfPlaneCover (ι u) = F (D.model.halfPlaneCover u)) ∧
      RiemannAntianalyticMap D.riemannSurface.toRiemannAtlas T.riemannSurface.toRiemannAtlas F ∧
      F '' D.kernel = T.kernel ∧ F '' closure D.kernel = closure T.kernel ∧
      (∀ x, T.projection (F x) = D.projection x) ∧
      ∀ i t, (T.cuff i).curve t = F ((D.cuff (perm i)).curve t) := by
  obtain ⟨A, w, F, hglobalcover, hFcover, hFanti, hK, _hcl, hproj⟩ :=
    originalMirror_exists_pantsExtension_transport R M N P D.seed
  let ι₀ : ℍ ≃ᵢ ℍ := (hGLIsometry UpperHalfPlane.J).trans (hSLIsometry A)
  have hQ : IsHyperbolicPairOfPants N P := by
    have h := D.pants.map_covering_isometry (Homeomorph.refl X) ι₀ hglobalcover
    simpa using h
  obtain ⟨S, hS, _hSproj⟩ := D.exists_canonical_projection_realSL
  let ι : ℍ ≃ᵢ ℍ := (hSLIsometry S).trans ι₀
  have hcover (u : ℍ) : (pantsNielsenExtensionModel N P w).halfPlaneCover (ι u) =
      F (D.model.halfPlaneCover u) :=
    (hFcover (S • u)).trans (congrArg F (hS u))
  have hproj' (x : D.Extension) :
      pantsNielsenExtensionProjection N P w (F x) = D.projection x := by
    refine (hproj x).trans ?_
    obtain ⟨u, rfl⟩ := mobiusDomainProjection_surjective
      (pantsNielsenExtensionDomain M P D.seed) x
    exact (D.projection_eq u).symm
  obtain ⟨T, e, he, heanti, heK, hecl, heproj, hecuff⟩ :=
    D.exists_actual_antianalytic_transport target perm (Homeomorph.refl X) hQ w F ι
      hcover hFanti hK hproj' (by
        intro i
        change range (target i).curve = (fun x : X => x) '' range (global (perm i)).curve
        exact (hglobal i).trans (image_id' _).symm)
  exact ⟨T, e, ι, he, heanti, heK, hecl, heproj, hecuff⟩

end LowDimensionalTopology.Geometry.Teichmuller.GeneralQC
