/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.ClosedRetainedConformalPresentation
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticLifting

/-! Construct retained conformal presentations by filling the given interior inside a compact surface. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Surfaces


variable {S : Type} [TopologicalSpace S] {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
variable {Y : Type} [TopologicalSpace Y] (R : ClosedRiemannSurface Y)

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion of the retained interior is analytic in its inherited atlas. -/
theorem FiniteRetainedBoundaryData.interiorOpen_analytic (D : FiniteRetainedBoundaryData R) :
    RiemannAnalyticMap D.interiorAtlas R.toRiemannAtlas (Subtype.val : D.interiorOpen → Y) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  have h := riemannAnalyticMap_of_contMDiff_ofManifold D.interior_inclusion_contMDiff
  simp only [RiemannAtlas.ofManifold_toChartedSpace] at h
  convert h using 1
  rfl

/-- An embedding into a closed surface realizing the actual retained carrier
and its actual interior gives the required biholomorphic presentation.
No conformal structure on a boundary circle is required. -/
theorem hasFiniteRetainedConformalPresentation_of_embedding (D : FiniteRetainedBoundaryData R)
    (i : S → Y) (hi : IsEmbedding i)
    (hS : range i = {y | y ∉ (D.punctures : Set Y) ∧ ∀ j, y ∉ (D.disks j).openDisk})
    (hU : range (i ∘ (Subtype.val : U → S)) = D.interiorOpen)
    (ha : RiemannAnalyticMap A R.toRiemannAtlas (i ∘ (Subtype.val : U → S))) :
    HasFiniteRetainedConformalPresentation U A := by
  let E : S ≃ₜ D.Carrier := hi.toHomeomorph.trans (Homeomorph.setCongr hS)
  let e : U ≃ₜ D.interiorOpen := (hi.comp IsEmbedding.subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr hU)
  have he : RiemannAnalyticMap A D.interiorAtlas e :=
    RiemannAnalyticMap.of_comp_localHomeomorph
      (FiniteRetainedBoundaryData.interiorOpen_analytic R D)
      D.interiorOpen.isOpenEmbedding'.isLocalHomeomorph e.continuous ha
  refine ⟨Y, inferInstance, R, D, E.symm, e.symm, ?_, riemannAnalyticMap_homeomorph_symm e he, he⟩
  intro x
  apply E.injective
  rw [E.apply_symm_apply]
  exact Subtype.ext (congrArg Subtype.val (e.apply_symm_apply x)).symm

/-- A finite complement in a compact analytic extension is enough when
all ends are punctures and the prescribed interior is the whole surface. -/
theorem hasFiniteRetainedConformalPresentation_of_finite_complement
    (i : S → Y) (hi : IsEmbedding i) (hf : (range i)ᶜ.Finite)
    (hU : ∀ x : S, x ∈ U)
    (ha : RiemannAnalyticMap A R.toRiemannAtlas (i ∘ (Subtype.val : U → S))) :
    HasFiniteRetainedConformalPresentation U A := by
  classical
  let D : FiniteRetainedBoundaryData R :=
    { punctures := hf.toFinset
      circleCount := 0
      disks := Fin.elim0
      disjoint_closures := by intro j; exact Fin.elim0 j
      punctures_disjoint_closures := by intro j; exact Fin.elim0 j }
  refine hasFiniteRetainedConformalPresentation_of_embedding R D i hi ?_ ?_ ha
  · ext y
    simp [D]
  · have hs : Function.Surjective (Subtype.val : U → S) := fun x => ⟨⟨x, hU x⟩, rfl⟩
    rw [range_comp, hs.range_eq, image_univ]
    ext y
    simp [FiniteRetainedBoundaryData.interiorOpen, D]

end LowDimensionalTopology.Geometry.Surfaces
