module

public import LowDimensionalTopology.Geometry.Surfaces.FiniteSpectrumMinSlice

/-! The exact projective finite-positive spectrum domain is homeomorphic
to its unique minimum-one representative section. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set

namespace LowDimensionalTopology.Geometry.Surfaces

variable {X : Type} [TopologicalSpace X] {κ : Type*}
    (F : Finset κ) (hF : F.Nonempty) (a : κ → EssentialSimpleFreeClass X)

/-- A minimum-one representative is exactly the canonical original
finite-coordinate section of its ray. -/
theorem finiteSpectrumMinSection_eq_of_testMin_one
    (w : finiteSpectrumProjectiveDomain F a) (f : NonzeroNonnegativeSpectrum X)
    (hπ : projectivizeNonnegativeSpectrum f = w.val) (hm : testMin F hF a f.val = 1) :
    finiteSpectrumMinSection F hF a w = f := by
  have hp : f ∈ positiveFiniteSpectrumDomain F a :=
    (mem_positiveFiniteSpectrumDomain_iff F hF a f).mpr (by rw [hm]; exact zero_lt_one)
  rw [finiteSpectrumMinSection_eq_normalize F hF a w ⟨f, hp⟩ hπ]
  apply Subtype.ext
  funext b
  apply NNReal.eq
  change (testMin F hF a f.val)⁻¹ * (f.val b : ℝ) = (f.val b : ℝ)
  rw [hm, inv_one, one_mul]

set_option backward.isDefEq.respectTransparency false in
/-- The projective spectrum region and its actual minimum-one section
retain exactly their original quotient and subspace topologies. -/
def finiteSpectrumMinimumOneHomeomorph :
    finiteSpectrumProjectiveDomain F a ≃ₜ
      {f : NonzeroNonnegativeSpectrum X // testMin F hF a f.val = 1} where
  toFun w := ⟨finiteSpectrumMinSection F hF a w, testMin_finiteSpectrumMinSection F hF a w⟩
  invFun f := ⟨projectivizeNonnegativeSpectrum f.val, f.val,
    (mem_positiveFiniteSpectrumDomain_iff F hF a f.val).mpr (by
      have h := f.property
      rw [h]
      exact zero_lt_one), rfl⟩
  left_inv w := Subtype.ext (projectivize_finiteSpectrumMinSection F hF a w)
  right_inv f := Subtype.ext
    (finiteSpectrumMinSection_eq_of_testMin_one F hF a _ f.val rfl f.property)
  continuous_toFun := (continuous_finiteSpectrumMinSection F hF a).subtype_mk _
  continuous_invFun :=
    (isQuotientMap_projectivizeNonnegativeSpectrum.continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem projectivize_finiteSpectrumMinimumOneHomeomorph
    (w : finiteSpectrumProjectiveDomain F a) :
    projectivizeNonnegativeSpectrum (finiteSpectrumMinimumOneHomeomorph F hF a w).val = w.val :=
  projectivize_finiteSpectrumMinSection F hF a w

end LowDimensionalTopology.Geometry.Surfaces
