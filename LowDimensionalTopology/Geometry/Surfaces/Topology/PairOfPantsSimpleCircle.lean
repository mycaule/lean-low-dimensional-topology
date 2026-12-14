/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.ThreeCapsSimpleCircle
public import LowDimensionalTopology.Geometry.Surfaces.Topology.StandardPantsCapCollars

/-! The actual standard pants has no additional simple-circle classes:
every embedded circle is nullhomotopic or has a representative in one of the
three actual peripheral patches, through a homotopy in the same pants. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open GraphMinor.Surface Mobius

/-- A full parametrized simple circle in the actual planar pants is either
nullhomotopic or homotopic, inside the same pants, to a circle in one labelled
outer/left/right peripheral patch. -/
theorem pantsPlanarRegion_simple_circle_null_or_end
    (f : C(Circle, pantsPlanarRegion)) (hf : Function.Injective f) :
    f.Nullhomotopic ∨ ∃ (i : Fin 3) (g : C(Circle, pantsPlanarRegion)),
      f.Homotopic g ∧ ∀ z, g z ∈ ![pantsOuterPatch, pantsLeftPatch, pantsRightPatch] i := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let C : Fin 3 → Set S := fun i => range (pantsStandardSphereCap i)
  let Z : Set S := (⋃ i, C i)ᶜ
  let e : Z ≃ₜ pantsPlanarRegion := pantsStandardSphereComplementHomeomorph
  let fS : C(Circle, Z) := ⟨fun z => e.symm (f z), e.symm.continuous.comp f.continuous⟩
  have hef : (⟨e, e.continuous⟩ : C(Z, pantsPlanarRegion)).comp fS = f := by
    ext z
    exact congrArg Subtype.val (e.apply_symm_apply (f z))
  have hfS : Function.Injective fS := e.symm.injective.comp hf
  have hS : IsSphere S :=
    ⟨pantsComplexSphereHomeomorph.symm.trans complexPlane.toHomeomorph.onePointCongr⟩
  have hCU (i : Fin 3) : discBd (C i) ⊆ pantsStandardCapNeighborhood i :=
    (discBd_subset (C i)).trans (pantsStandardSphereCap_subset_neighborhood i)
  rcases sphere_three_caps_simple_circle_null_or_near_cap hS C
      pantsStandardSphereCap_isClosedDisc pantsStandardCapNeighborhood
      pantsStandardCapNeighborhood_isOpen hCU fS hfS with hnull | ⟨i, g, hfg, hg⟩
  · left
    have hh := hnull.comp_right (⟨e, e.continuous⟩ : C(Z, pantsPlanarRegion))
    rw [hef] at hh
    exact hh
  · right
    let gP : C(Circle, pantsPlanarRegion) := ⟨fun z => e (g z), e.continuous.comp g.continuous⟩
    refine ⟨i, gP, ?_, ?_⟩
    · have hh := ContinuousMap.Homotopic.comp
        (ContinuousMap.Homotopic.refl (⟨e, e.continuous⟩ : C(Z, pantsPlanarRegion))) hfg
      rw [hef] at hh
      exact hh
    · intro z
      apply pantsStandardCapNeighborhood_mem_patch i (gP z)
      have hcoord : pantsComplexSphereHomeomorph (((e (g z)).val : ℂ) : ExtendedComplex) =
          (g z).val := congrArg Subtype.val (e.symm_apply_apply (g z))
      change pantsComplexSphereHomeomorph (((e (g z)).val : ℂ) : ExtendedComplex) ∈ _
      rw [hcoord]
      exact hg z

end LowDimensionalTopology.Geometry.Surfaces
