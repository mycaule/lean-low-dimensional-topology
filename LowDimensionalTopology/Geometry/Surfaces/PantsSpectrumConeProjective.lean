/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.FiniteSpectrumMinProduct
public import LowDimensionalTopology.Geometry.Surfaces.WeightedIntersectionClosure

/-! The original weighted-intersection closure in a positive pants-coordinate
region projects onto the corresponding open region of the original boundary. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X) {g : ℕ}
    (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    {ι : Type*} (F : Finset ι) (a : ι → EssentialSimpleFreeClass X)
local notation "V₀" => NonzeroNonnegativeSpectrum X
local notation "P₀" => ProjectiveNonnegativeSpectrum X
local notation "π" => projectivizeNonnegativeSpectrum (X := X)

/-- Membership concerns the independent original weighted closure, not an
assumed identification with a space of geometric foliations. -/
theorem projectivize_mem_boundary_iff_weightedClosure (f : V₀) :
    π f ∈ originalThurstonBoundary R hg hgenus ↔
      f.val ∈ nonzeroWeightedIntersectionSpectrumClosure R hg hgenus := by
  rw [projectivizeNonnegativeSpectrum_mem_originalThurstonBoundary_iff]
  change _ ↔ _ ∧ f.val ∉ ({0} : Set (NonnegativeSpectrum X))
  exact ⟨fun h => ⟨h, fun hz => f.property (mem_singleton_iff.mp hz)⟩, And.left⟩

/-- The same original closure cone restricted by the finite positive coordinates. -/
def positivePantsSpectrumCone : Set (V₀) :=
  {f | f.val ∈ nonzeroWeightedIntersectionSpectrumClosure R hg hgenus ∧
    f ∈ positiveFiniteSpectrumDomain F a}

/-- Projectivization retains exactly the boundary rays with these positive coordinates. -/
theorem projectivize_positivePantsSpectrumCone :
    π '' positivePantsSpectrumCone R hg hgenus F a =
      originalThurstonBoundary R hg hgenus ∩ finiteSpectrumProjectiveDomain F a := by
  ext w
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨(projectivize_mem_boundary_iff_weightedClosure R hg hgenus f).mpr hf.1,
      ⟨f, hf.2, rfl⟩⟩
  · rintro ⟨hw, f, hf, hfw⟩
    refine ⟨f, ⟨?_, hf⟩, hfw⟩
    apply (projectivize_mem_boundary_iff_weightedClosure R hg hgenus f).mp
    rwa [hfw]

theorem mem_projectivize_positivePantsSpectrumCone (w : P₀) :
    w ∈ π '' positivePantsSpectrumCone R hg hgenus F a ↔
      w ∈ originalThurstonBoundary R hg hgenus ∩ finiteSpectrumProjectiveDomain F a := by
  rw [projectivize_positivePantsSpectrumCone]

/-- Flattening the two actual subspace conditions changes neither the value
nor the inherited topology of the original projective spectrum. -/
def pantsSpectrumConeProjectiveHomeomorph :
    {w : finiteSpectrumProjectiveDomain F a //
      w.val ∈ originalThurstonBoundary R hg hgenus} ≃ₜ
      π '' positivePantsSpectrumCone R hg hgenus F a where
  toFun w := ⟨w.val.val, (mem_projectivize_positivePantsSpectrumCone R hg hgenus F a _).mpr
    ⟨w.property, w.val.property⟩⟩
  invFun w :=
    ⟨⟨w.val, ((mem_projectivize_positivePantsSpectrumCone R hg hgenus F a _).mp w.property).2⟩,
      ((mem_projectivize_positivePantsSpectrumCone R hg hgenus F a _).mp w.property).1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

@[simp] theorem pantsSpectrumConeProjectiveHomeomorph_apply_val
    (w : {w : finiteSpectrumProjectiveDomain F a //
      w.val ∈ originalThurstonBoundary R hg hgenus}) :
    (pantsSpectrumConeProjectiveHomeomorph R hg hgenus F a w).val = w.val.val := rfl

@[simp] theorem pantsSpectrumConeProjectiveHomeomorph_symm_val
    (w : π '' positivePantsSpectrumCone R hg hgenus F a) :
    ((pantsSpectrumConeProjectiveHomeomorph R hg hgenus F a).symm w).val.val = w.val := rfl

end LowDimensionalTopology.Geometry.Surfaces
