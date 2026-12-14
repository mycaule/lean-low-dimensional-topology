module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ShortGeodesicCriticalSides
public import LowDimensionalTopology.Geometry.Fuchsian.Geodesic.SimpleClosedCurves

/-!
# The actual full periods of the two simple critical axes

Integer characters of the already faithful free product force each original
side element to generate its whole axis stabilizer. The accepted physical-axis
constructor then supplies both genuine original geodesic records on the same
whole-disc quotient, with injective period circles and the actual covered
matrices retained.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Fuchsian

open Hyperbolic Mobius Surfaces DiscreteGroups
open DiscreteGroups.Action.Actions

def torusCriticalCharacter (b : Bool) : torusExampleGroup →* Multiplicative ℤ :=
  (Monoid.CoprodI.lift (fun c : Bool =>
    if c = b then MonoidHom.id (Multiplicative ℤ) else 1)).comp
      torusCriticalFreeProductEquiv.symm.toMonoidHom

theorem torusCriticalCharacter_pair (b c : Bool) :
    torusCriticalCharacter b (torusExamplePairElement c) =
      if c = b then Multiplicative.ofAdd (1 : ℤ) else 1 := by
  have he : torusCriticalFreeProductEquiv
      (@Monoid.CoprodI.of Bool (fun _ => Multiplicative ℤ) _ c
        (Multiplicative.ofAdd (1 : ℤ))) = torusExamplePairElement c := by
    apply Subtype.ext
    change nativeConformalSubgroupMobiusHom torusNativeGroup torusNativeGroup_le_conformal
      ⟨torusNativeFreeLift (Monoid.CoprodI.of (Multiplicative.ofAdd (1 : ℤ))), _⟩ =
        realSLMobius (torusPairSL c)
    simp only [torusNativeFreeLift, Monoid.CoprodI.lift_of, torusNativeFactorMap,
      zpowersHom_apply, show (Multiplicative.ofAdd (1 : ℤ)).toAdd = (1 : ℤ) from rfl,
      zpow_one]
    exact nativeConformalSubgroupMobiusHom_matrix _ _ _ _
  rw [← he]
  simp only [torusCriticalCharacter, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply, Monoid.CoprodI.lift_of]
  by_cases hc : c = b <;> simp [hc]

def torusCriticalAxis (b : Bool) : HalfPlaneLine :=
  hHyperbolicAxis (torusPairSL b) (torusPairSL_hyperbolic b).1.1
    (by rw [torusPairSL_trace_squared]; norm_num)

def torusCriticalStableAxis (b : Bool) :
    MobiusStableSubset torusExampleData.asFuchsianDisc.domain where
  carrier := extendedHalfPlanePoint '' (torusCriticalAxis b).carrier
  subset_domain := by
    rintro _ ⟨z, _, rfl⟩
    exact ⟨(z : ℂ), z.im_pos, rfl⟩
  stable := by
    exact ((isSimple_iff_native_axis_stable torusExampleGroup (torusPairSL b)
      (torusPairSL_hyperbolic b).1.1
      (by rw [torusPairSL_trace_squared]; norm_num)
      (fun g hg => mobius_preserves_halfPlane_exists_SL g
        (torusExampleData.preserves ⟨g, hg⟩))).mp (torusPair_isSimple b)).2

theorem torusCriticalAxis_self_image (b : Bool) :
    (realSLMobius (torusPairSL b)).val '' (torusCriticalStableAxis b).carrier =
      (torusCriticalStableAxis b).carrier := by
  change (realSLMobius (torusPairSL b)).val ''
    (extendedHalfPlanePoint '' (torusCriticalAxis b).carrier) = _
  rw [halfPlaneSpherePoint_image_realSL]
  change extendedHalfPlanePoint ''
    ((fun z : ℍ => torusPairSL b • z) '' (torusCriticalAxis b).carrier) =
      extendedHalfPlanePoint '' (torusCriticalAxis b).carrier
  simpa only [torusCriticalAxis] using congrArg (extendedHalfPlanePoint '' ·)
    (hHyperbolicAxis_invariant (torusPairSL b) (torusPairSL_hyperbolic b).1.1
      (by rw [torusPairSL_trace_squared]; norm_num))

/-- The displayed side element, rather than an unspecified primitive root,
generates the full actual stabilizer of its simple axis. -/
theorem torusCriticalAxis_stabilizer (b : Bool) :
    (torusCriticalStableAxis b).stabilizer =
      Subgroup.zpowers (realSLMobius (torusPairSL b)) := by
  let S := torusCriticalStableAxis b
  have hno : ∀ f ∈ torusExampleGroup, MobiusElliptic f → f ^ 2 ≠ 1 := by
    intro f hf he
    exact (torusExampleGroup_no_elliptic f hf he.1 he).elim
  obtain ⟨⟨g, _, hgen⟩, _, _⟩ :=
    hyperbolic_axis_stabilizer_generated_quotient_circle_embeds S
      torusExampleData.discontinuous
      (fun f hf => torusExampleData.preserves ⟨f, hf⟩) hno
      (torusCriticalAxis b) rfl (realSLMobius (torusPairSL b))
      (torusExamplePairElement b).property (torusPairSL_hyperbolic b)
      (torusCriticalAxis_self_image b)
  let K := S.stabilizer
  let : IsCyclic K := by
    change IsCyclic S.stabilizer
    rw [hgen]
    infer_instance
  let f : K := ⟨realSLMobius (torusPairSL b),
    ⟨(torusExamplePairElement b).property, torusCriticalAxis_self_image b⟩⟩
  let χ : K →* Multiplicative ℤ :=
    (torusCriticalCharacter b).comp (Subgroup.inclusion S.stabilizer_le)
  have hχ : χ f = Multiplicative.ofAdd (1 : ℤ) := by
    change torusCriticalCharacter b (torusExamplePairElement b) = _
    simpa using torusCriticalCharacter_pair b b
  have hfull : Subgroup.zpowers f = ⊤ := cyclic_zpowers_eq_top_of_int_character_one χ f hχ
  apply le_antisymm
  · intro a ha
    have ham : (⟨a, ha⟩ : K) ∈ Subgroup.zpowers f := by rw [hfull]; trivial
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp ham
    exact Subgroup.mem_zpowers_iff.mpr ⟨m, congrArg Subtype.val hm⟩
  · exact Subgroup.zpowers_le.mpr f.property

theorem torusCriticalDiscAxis_stable (b : Bool) :
    MobiusStableSet (subgroupConjugate cayleyMobius torusExampleGroup)
      (cayleyMobius.val '' (halfPlaneBoundaryPoint '' (torusCriticalAxis b).carrier)) := by
  exact (mobiusStableSet_conjugation torusExampleGroup
    (torusCriticalStableAxis b).carrier cayleyMobius).mpr (torusCriticalStableAxis b).stable

theorem torusCriticalDiscAxis_stabilizer (b : Bool) :
    mobiusSetStabilizer (subgroupConjugate cayleyMobius torusExampleGroup)
      (cayleyMobius.val '' (halfPlaneBoundaryPoint '' (torusCriticalAxis b).carrier)) =
        Subgroup.zpowers (cayleyMobius * realSLMobius (torusPairSL b) * cayleyMobius⁻¹) := by
  change ((torusCriticalStableAxis b).conjugate cayleyMobius).stabilizer = _
  rw [MobiusStableSubset.conjugate_stabilizer, torusCriticalAxis_stabilizer,
    subgroupConjugate, MonoidHom.map_zpowers]
  rfl

/-- Each original side matrix yields a single-traversal original closed
geodesic on the same complete quotient model. -/
theorem torusCritical_original_geodesic_exists (b : Bool) :
    ∃ q : OriginalClosedGeodesic torusCriticalModel,
      LiZhongQC.Covers torusCriticalModel.halfPlaneCover (torusPairSL b) q.toLoop ∧
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) →
        MobiusDomainQuotient torusExampleData.cayleyData.domain) ∧
      range q.curve = torusCriticalModel.halfPlaneCover '' (torusCriticalAxis b).carrier := by
  obtain ⟨q, hq, hinj, htrace⟩ :=
    exists_original_simple_closed_geodesic_of_physical_primitive_axis
      torusExampleData.cayleyData torusCriticalDisc_no_elliptic
      (torusPairSL b) (torusPairSL_hyperbolic b).1.1
      (by rw [torusPairSL_trace_squared]; norm_num)
      ((mem_subgroupConjugate_iff _ _ _).mpr
        ⟨realSLMobius (torusPairSL b), (torusExamplePairElement b).property, rfl⟩)
      (torusCriticalDiscAxis_stable b) (torusCriticalDiscAxis_stabilizer b)
  refine ⟨q, hq, hinj, ?_⟩
  have hcover : torusCriticalModel.halfPlaneCover = fun z : ℍ =>
      mobiusDomainProjection torusExampleData.cayleyData.domain
        (torusExampleData.cayleyData.finiteCoordinate.symm (halfPlaneToDisc z)) := rfl
  simpa only [image_image, torusCriticalAxis, hcover] using htrace

end LowDimensionalTopology.Geometry.Fuchsian
