module

public import LowDimensionalTopology.Geometry.Fuchsian.Examples.PrimitiveSimpleHyperbolicExample
public import LowDimensionalTopology.Geometry.Fuchsian.PantsPrimitiveAxisGeodesic
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ShortOriginalClosedGeodesics
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# The existing ideal-quadrilateral group as an original quotient model

The proved faithful free-product presentation excludes elliptics in the same
explicit group. Its Cayley conjugate therefore gives the original whole-disc
quotient model. Both original side matrices have the required critical
translation length; no simple closed-geodesic witness is assumed here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Fuchsian

open Hyperbolic Mobius Surfaces DiscreteGroups
open DiscreteGroups.Action.Actions Monoid.CoprodI

def torusCriticalFreeProductEquiv :
    Monoid.CoprodI (fun _ : Bool => Multiplicative ℤ) ≃* torusExampleGroup :=
  ((MonoidHom.ofInjective torusNativeFreeLift_injective).trans
    (MulEquiv.subgroupCongr torusNativeFreeLift_range)).trans torusNativeOriginalEquiv

def torusCriticalFreeBasis : FreeGroupBasis (Σ _ : Bool, Unit) torusExampleGroup :=
  (FreeGroupBasis.coprodI (fun _ : Bool =>
    FreeGroupBasis.ofRepr (FreeGroup.mulEquivIntOfUnique (α := Unit)).symm)).map
      torusCriticalFreeProductEquiv

/-- Freeness and actual discreteness exclude every nontrivial elliptic in
the original ideal-quadrilateral matrix group. -/
theorem torusExampleGroup_no_elliptic :
    ∀ g ∈ torusExampleGroup, g ≠ 1 → ¬ MobiusElliptic g := by
  intro g hg hne he
  have hfin := discrete_elliptic_finiteOrder torusExampleGroup
    torusExampleData.discrete g hg he
  obtain ⟨n, hn, hpow⟩ := hfin.exists_pow_eq_one
  let a : torusExampleGroup := ⟨g, hg⟩
  have ha : a ^ n = 1 := Subtype.ext hpow
  have hr : (torusCriticalFreeBasis.repr a) ^ n =
      (torusCriticalFreeBasis.repr (1 : torusExampleGroup)) ^ n := by
    rw [← map_pow, ← map_pow, one_pow, ha]
  have haone : a = 1 := torusCriticalFreeBasis.repr.injective
    (pow_left_injective hn.ne' hr)
  exact hne (congrArg Subtype.val haone)

/-- The same group in the genuine unit-disc coordinate has no elliptics. -/
theorem torusCriticalDisc_no_elliptic :
    ∀ g ∈ subgroupConjugate cayleyMobius torusExampleGroup,
      g ≠ 1 → ¬ MobiusElliptic g := by
  intro g hg hne he
  obtain ⟨f, hf, rfl⟩ := (mem_subgroupConjugate_iff _ _ _).mp hg
  have hfne : f ≠ 1 := by
    intro h
    exact hne (by simp [h])
  exact torusExampleGroup_no_elliptic f hf hfne
    ((mobiusElliptic_conjugation f cayleyMobius).mp he)

/-- The literal quotient Riemann surface of the existing full disc group. -/
def torusCriticalSurface : RiemannSurface
    (MobiusDomainQuotient torusExampleData.cayleyData.domain) :=
  threeBoundaryQuotientRiemannSurface torusExampleData.cayleyData

/-- Its identity quotient presentation is an original whole-disc model. -/
def torusCriticalModel : HyperbolicSurfaceModel torusCriticalSurface :=
  threeBoundaryQuotientModel torusExampleData.cayleyData torusCriticalDisc_no_elliptic

/-- Both existing side matrices have exactly the critical metric translation
length, from their proved trace-squared value eight. -/
theorem torusPair_translationLength_eq_shortCutoff (b : Bool) :
    hTranslationLength (hSLIsometry (torusPairSL b)) = shortClosedGeodesicCutoff := by
  have hA : realSLMobius (torusPairSL b) ≠ 1 := (torusPairSL_hyperbolic b).1.1
  have ht : 4 < (Matrix.trace (torusPairSL b).val) ^ 2 := by
    rw [torusPairSL_trace_squared]
    norm_num
  have hT := hHyperbolic_translationLength_pos (torusPairSL b) hA ht
  have hc := hHyperbolic_translation_trace (torusPairSL b) hA ht
  rw [torusPairSL_trace_squared] at hc
  have hs : 0 ≤ Real.sinh (hTranslationLength (hSLIsometry (torusPairSL b)) / 2) :=
    Real.sinh_nonneg_iff.mpr (by positivity)
  have hsone : Real.sinh (hTranslationLength (hSLIsometry (torusPairSL b)) / 2) = 1 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq
      (hTranslationLength (hSLIsometry (torusPairSL b)) / 2)]
  have he := Real.sinh_injective (hsone.trans sinh_shortClosedGeodesicCutoff_half.symm)
  linarith

end LowDimensionalTopology.Geometry.Fuchsian
