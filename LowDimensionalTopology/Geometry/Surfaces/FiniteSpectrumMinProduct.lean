/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.FiniteSpectrumMinSlice

/-! The actual positive finite-coordinate cone is the product of its original
projective quotient region with its coordinate-minimum radial parameter. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
namespace LowDimensionalTopology.Geometry.Surfaces

variable {X : Type} [TopologicalSpace X] {ι : Type*}
local notation "V₀" => NonzeroNonnegativeSpectrum X
local notation "π" => projectivizeNonnegativeSpectrum (X := X)

/-- Joint continuity includes the variable radial parameter in the original product topology. -/
theorem continuous_scaleNonzeroNonnegativeSpectrumPositive_joint :
    Continuous (fun z : Ioi (0 : ℝ) × (V₀) =>
      scaleNonzeroNonnegativeSpectrumPositive z.1 z.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro β
  exact ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp ((continuous_apply β).comp
      (continuous_subtype_val.comp continuous_snd)))).subtype_mk _

variable (F : Finset ι) (hF : F.Nonempty) (a : ι → EssentialSimpleFreeClass X)

theorem scale_finiteSpectrumMinSection (f : positiveFiniteSpectrumDomain F a) :
    scaleNonzeroNonnegativeSpectrumPositive
      ⟨testMin F hF a f.val.val,
        (mem_positiveFiniteSpectrumDomain_iff F hF a f.val).mp f.property⟩
      (finiteSpectrumMinSection F hF a ⟨π f.val, ⟨f.val, f.property, rfl⟩⟩) = f.val := by
  rw [finiteSpectrumMinSection_eq_normalize F hF a _ f rfl]
  apply Subtype.ext
  funext β
  apply Subtype.ext
  change testMin F hF a f.val.val *
    ((testMin F hF a f.val.val)⁻¹ * (f.val.val β : ℝ)) = (f.val.val β : ℝ)
  rw [← mul_assoc, mul_inv_cancel₀
    (ne_of_gt ((mem_positiveFiniteSpectrumDomain_iff F hF a f.val).mp f.property)), one_mul]

/-- Quotient ray and its actual finite coordinate minimum. -/
def finiteSpectrumMinCoordinates (f : positiveFiniteSpectrumDomain F a) :
    finiteSpectrumProjectiveDomain F a × Ioi (0 : ℝ) :=
  (⟨π f.val, ⟨f.val, f.property, rfl⟩⟩,
    ⟨testMin F hF a f.val.val,
      (mem_positiveFiniteSpectrumDomain_iff F hF a f.val).mp f.property⟩)

/-- Rescale the unique minimum-one representative by its positive radius. -/
def finiteSpectrumMinUncoordinates (z : finiteSpectrumProjectiveDomain F a × Ioi (0 : ℝ)) :
    positiveFiniteSpectrumDomain F a :=
  ⟨scaleNonzeroNonnegativeSpectrumPositive z.2 (finiteSpectrumMinSection F hF a z.1), by
    rw [mem_positiveFiniteSpectrumDomain_iff F hF a]
    change 0 < testMin F hF a (scaleNonnegativeSpectrumPositive z.2 _)
    rw [testMin_scale, testMin_finiteSpectrumMinSection, mul_one]
    exact z.2.property⟩

theorem finiteSpectrumMinUncoordinates_coordinates (f : positiveFiniteSpectrumDomain F a) :
    finiteSpectrumMinUncoordinates F hF a (finiteSpectrumMinCoordinates F hF a f) = f :=
  Subtype.ext (scale_finiteSpectrumMinSection F hF a f)

theorem finiteSpectrumMinCoordinates_uncoordinates
    (z : finiteSpectrumProjectiveDomain F a × Ioi (0 : ℝ)) :
    finiteSpectrumMinCoordinates F hF a (finiteSpectrumMinUncoordinates F hF a z) = z := by
  apply Prod.ext
  · apply Subtype.ext
    exact (projectivize_nonzeroNonnegativeSpectrumScaleHomeomorph z.2
      (finiteSpectrumMinSection F hF a z.1)).trans
      (projectivize_finiteSpectrumMinSection F hF a z.1)
  · apply Subtype.ext
    change testMin F hF a (scaleNonnegativeSpectrumPositive z.2 _) = z.2.val
    rw [testMin_scale, testMin_finiteSpectrumMinSection, mul_one]

theorem continuous_finiteSpectrumMinCoordinates : Continuous (finiteSpectrumMinCoordinates F hF a) := by
  have hp : Continuous (fun f : positiveFiniteSpectrumDomain F a =>
      (⟨π f.val, ⟨f.val, f.property, rfl⟩⟩ : finiteSpectrumProjectiveDomain F a)) :=
    (isQuotientMap_projectivizeNonnegativeSpectrum.continuous.comp continuous_subtype_val).subtype_mk _
  have hm : Continuous (fun f : positiveFiniteSpectrumDomain F a =>
      (⟨testMin F hF a f.val.val,
        (mem_positiveFiniteSpectrumDomain_iff F hF a f.val).mp f.property⟩ : Ioi (0 : ℝ))) :=
    ((continuous_testMin F hF a).comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  exact hp.prodMk hm

theorem continuous_finiteSpectrumMinUncoordinates :
    Continuous (finiteSpectrumMinUncoordinates F hF a) := by
  have hc : Continuous (fun z : finiteSpectrumProjectiveDomain F a × Ioi (0 : ℝ) =>
      scaleNonzeroNonnegativeSpectrumPositive z.2 (finiteSpectrumMinSection F hF a z.1)) :=
    continuous_scaleNonzeroNonnegativeSpectrumPositive_joint.comp
      (continuous_snd.prodMk ((continuous_finiteSpectrumMinSection F hF a).comp continuous_fst))
  exact hc.subtype_mk _

/-- The radial parameter is the actual minimum of the chosen finite
coordinates, so the original threshold one remains exactly threshold one. -/
def finiteSpectrumMinHomeomorph : positiveFiniteSpectrumDomain F a ≃ₜ
    finiteSpectrumProjectiveDomain F a × Ioi (0 : ℝ) where
  toFun := finiteSpectrumMinCoordinates F hF a
  invFun := finiteSpectrumMinUncoordinates F hF a
  left_inv := finiteSpectrumMinUncoordinates_coordinates F hF a
  right_inv := finiteSpectrumMinCoordinates_uncoordinates F hF a
  continuous_toFun := continuous_finiteSpectrumMinCoordinates F hF a
  continuous_invFun := continuous_finiteSpectrumMinUncoordinates F hF a

@[simp] theorem finiteSpectrumMinHomeomorph_fst (f : positiveFiniteSpectrumDomain F a) :
    ((finiteSpectrumMinHomeomorph F hF a f).1).val = π f.val := rfl

@[simp] theorem finiteSpectrumMinHomeomorph_snd (f : positiveFiniteSpectrumDomain F a) :
    ((finiteSpectrumMinHomeomorph F hF a f).2 : ℝ) = testMin F hF a f.val.val := rfl

@[simp] theorem finiteSpectrumMinHomeomorph_symm_val
    (z : finiteSpectrumProjectiveDomain F a × Ioi (0 : ℝ)) :
    ((finiteSpectrumMinHomeomorph F hF a).symm z).val =
      scaleNonzeroNonnegativeSpectrumPositive z.2 (finiteSpectrumMinSection F hF a z.1) := rfl

end LowDimensionalTopology.Geometry.Surfaces
