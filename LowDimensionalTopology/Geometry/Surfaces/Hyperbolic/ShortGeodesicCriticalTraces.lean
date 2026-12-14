module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ShortGeodesicCriticalStabilizers
public import LowDimensionalTopology.Geometry.Fuchsian.Dirichlet.SimpleAxisDirichletRegions
public import Mathlib.Data.Set.Countable

/-!
# Distinct intersecting traces in the original whole quotient

The two integer characters distinguish every translate of the two physical
axes. Countability of the same faithful free group then distinguishes their
projected images. Both axes contain the original point `I`, as certified by
their actual minimal metric displacement.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Fuchsian

open Hyperbolic Mobius Surfaces DiscreteGroups
open DiscreteGroups.Action.Actions

/-- The original quotient cover identifies precisely the original group orbits. -/
theorem torusCritical_cover_eq_iff (z w : ℍ) :
    letI := torusExampleData.nativeAction
    torusCriticalModel.halfPlaneCover z = torusCriticalModel.halfPlaneCover w ↔
      ∃ g : torusExampleGroup, g • z = w := by
  let := torusExampleData.nativeAction
  let e := subgroupConjugateEquivalence cayleyMobius torusExampleGroup
  change mobiusDomainProjection torusExampleData.cayleyData.domain
      (torusExampleData.cayleyCoordinate z) =
    mobiusDomainProjection torusExampleData.cayleyData.domain
      (torusExampleData.cayleyCoordinate w) ↔ _
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Quotient.exact h.symm
    refine ⟨e.symm g, ?_⟩
    apply torusExampleData.cayleyCoordinate.injective
    rw [torusExampleData.cayleyCoordinate_equivariant, e.apply_symm_apply]
    exact hg
  · rintro ⟨g, rfl⟩
    apply Eq.symm
    apply Quotient.sound
    exact ⟨e g, (torusExampleData.cayleyCoordinate_equivariant g z).symm⟩

/-- No original group element carries the second sphere axis to the first. -/
theorem torusCritical_sphere_axes_not_translates (g : torusExampleGroup) :
    g.val.val '' (torusCriticalStableAxis true).carrier ≠
      (torusCriticalStableAxis false).carrier := by
  intro he
  let a : torusExampleGroup := g * torusExamplePairElement true * g⁻¹
  have ha : a.val ∈ (torusCriticalStableAxis false).stabilizer := by
    refine ⟨a.property, ?_⟩
    change (g.val * realSLMobius (torusPairSL true) * g.val⁻¹).val ''
      (torusCriticalStableAxis false).carrier = (torusCriticalStableAxis false).carrier
    rw [← he, stableAxis_conjugate_image, torusCriticalAxis_self_image]
  rw [torusCriticalAxis_stabilizer] at ha
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp ha
  have hn' : torusExamplePairElement false ^ n = a := Subtype.ext hn
  have hχ := congrArg (torusCriticalCharacter true) hn'
  have hχa : torusCriticalCharacter true a = Multiplicative.ofAdd (1 : ℤ) := by
    simp only [a, map_mul, map_inv, torusCriticalCharacter_pair, ↓reduceIte]
    rw [mul_comm (torusCriticalCharacter true g) (Multiplicative.ofAdd (1 : ℤ)),
      mul_assoc, mul_inv_cancel, mul_one]
  rw [map_zpow, torusCriticalCharacter_pair,
    ite_eq_right (by decide : (false : Bool) ≠ true), one_zpow,
    hχa] at hχ
  have hz := congrArg Multiplicative.toAdd hχ
  norm_num at hz

/-- Hence the actual native h-lines are distinct for every original translate. -/
theorem torusCritical_axes_not_translates (g : torusExampleGroup) :
    letI := torusExampleData.nativeAction
    (g • ·) '' (torusCriticalAxis true).carrier ≠ (torusCriticalAxis false).carrier := by
  let := torusExampleData.nativeAction
  intro he
  apply torusCritical_sphere_axes_not_translates g
  change g.val.val '' (extendedHalfPlanePoint '' (torusCriticalAxis true).carrier) =
    extendedHalfPlanePoint '' (torusCriticalAxis false).carrier
  calc
    _ = extendedHalfPlanePoint '' ((g • ·) '' (torusCriticalAxis true).carrier) := by
      rw [image_image, image_image]
      apply Set.image_congr
      intro z _hz
      exact torusExampleData.nativeAction_boundary g z
    _ = _ := congrArg (extendedHalfPlanePoint '' ·) he

/-- The two complete axes have different images in the same whole quotient. -/
theorem torusCritical_axis_images_ne :
    torusCriticalModel.halfPlaneCover '' (torusCriticalAxis false).carrier ≠
      torusCriticalModel.halfPlaneCover '' (torusCriticalAxis true).carrier := by
  let := torusExampleData.nativeAction
  let : Countable (FreeGroup (Σ _ : Bool, Unit)) := inferInstanceAs (Countable (Quot _))
  let : Countable torusExampleGroup := torusCriticalFreeBasis.repr.injective.countable
  intro he
  let L := torusCriticalAxis false
  let T (g : torusExampleGroup) := torusExampleData.nativeLineImage (torusCriticalAxis true) g
  have hne (g : torusExampleGroup) : L ≠ T g := by
    intro h
    apply torusCritical_axes_not_translates g
    rw [torusExampleData.nativeLineImage_carrier]
    exact congrArg HalfPlaneLine.carrier h.symm
  have hcount : (⋃ g : torusExampleGroup, L.carrier ∩ (T g).carrier).Countable :=
    Set.countable_iUnion (fun g => (HalfPlaneLine.inter_subsingleton (hne g)).countable)
  have hL : L.carrier.Countable := hcount.mono (by
    intro z hz
    have hproj : torusCriticalModel.halfPlaneCover z ∈
        torusCriticalModel.halfPlaneCover '' (torusCriticalAxis true).carrier := by
      rw [← he]
      exact mem_image_of_mem _ hz
    obtain ⟨w, hw, hp⟩ := hproj
    obtain ⟨g, hg⟩ := (torusCritical_cover_eq_iff w z).mp hp
    apply mem_iUnion.mpr
    refine ⟨g, hz, ?_⟩
    rw [← torusExampleData.nativeLineImage_carrier]
    exact ⟨w, hw, hg⟩)
  obtain ⟨γ, hγ, hrange⟩ := L.exists_isometric_param
  have hreal : (univ : Set ℝ).Countable := (hL.preimage hγ.injective).mono (by
    intro t _ht
    change γ t ∈ L.carrier
    rw [← hrange]
    exact mem_range_self t)
  exact Set.not_countable_univ hreal

/-- The same original interior point lies on both actual hyperbolic axes. -/
theorem torusCritical_center_mem_axis (b : Bool) :
    UpperHalfPlane.I ∈ (torusCriticalAxis b).carrier := by
  have hA : realSLMobius (torusPairSL b) ≠ 1 := (torusPairSL_hyperbolic b).1.1
  have ht : 4 < (Matrix.trace (torusPairSL b).val) ^ 2 := by
    rw [torusPairSL_trace_squared]
    norm_num
  apply (hHyperbolic_translation_minimum (torusPairSL b) hA ht UpperHalfPlane.I).mp
  have hc : Real.cosh (dist UpperHalfPlane.I (torusPairSL b • UpperHalfPlane.I)) = 3 := by
    cases b
    · change Real.cosh (dist UpperHalfPlane.I (torusExampleFSL • UpperHalfPlane.I)) = 3
      rw [torusExampleFSL_center_image, UpperHalfPlane.cosh_dist']
      norm_num [UpperHalfPlane.I, metricProbe]
    · change Real.cosh (dist UpperHalfPlane.I (torusExampleGSL • UpperHalfPlane.I)) = 3
      rw [torusExampleGSL_center_image, UpperHalfPlane.cosh_dist']
      norm_num [UpperHalfPlane.I, metricProbe]
  have hT : Real.cosh (hTranslationLength (hSLIsometry (torusPairSL b))) = 3 := by
    have hhalf := hHyperbolic_translation_trace (torusPairSL b) hA ht
    rw [torusPairSL_trace_squared] at hhalf
    have hdouble := Real.cosh_two_mul (hTranslationLength (hSLIsometry (torusPairSL b)) / 2)
    have hsq := Real.cosh_sq_sub_sinh_sq
      (hTranslationLength (hSLIsometry (torusPairSL b)) / 2)
    rw [show 2 * (hTranslationLength (hSLIsometry (torusPairSL b)) / 2) =
      hTranslationLength (hSLIsometry (torusPairSL b)) by ring] at hdouble
    nlinarith
  exact Real.cosh_strictMonoOn.injOn dist_nonneg
    (hHyperbolic_translationLength_pos (torusPairSL b) hA ht).le (hc.trans hT.symm)

end LowDimensionalTopology.Geometry.Fuchsian
