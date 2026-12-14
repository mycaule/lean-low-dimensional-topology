module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.EmbeddedDeltaCollar

/-!
# Actual disc periods of original closed geodesics

A deck transformation of the original half-plane cover belongs, after Cayley
conjugation, to the original disc group. The quotient fiber and uniqueness of
covering lifts prove this for the same projection. A covered geodesic period
then supplies the required literal disc lift.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval MatrixGroups

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic Mobius

private def periodDiscCoordinate : ℍ ≃ₜ extendedUnitDisc :=
  cayleyHomeomorph.trans discFiniteHomeomorph.symm

private theorem periodDiscCoordinate_coe (z : ℍ) :
    (periodDiscCoordinate z).val = cayleyMobius.val (halfPlaneBoundaryPoint z) := by
  have he := discFiniteHomeomorph_symm_coe (halfPlaneToDisc z)
  change _ = cayleyMobius.val (((z : ℂ) : ExtendedComplex))
  rw [cayleyMobius_apply, extendedCayley_halfPlane]
  exact he

private theorem periodDiscCoordinate_smul
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℍ) :
    (periodDiscCoordinate (A • z)).val =
      (cayleyMobius * realSLMobius A * cayleyMobius⁻¹).val
        (periodDiscCoordinate z).val := by
  have hA : halfPlaneBoundaryPoint (A • z) =
      (realSLMobius A).val (halfPlaneBoundaryPoint z) := (realSLMobius_action A z).symm
  rw [periodDiscCoordinate_coe, periodDiscCoordinate_coe, hA]
  change cayleyMobius • (realSLMobius A • halfPlaneBoundaryPoint z) =
    (cayleyMobius * realSLMobius A * cayleyMobius⁻¹) •
      (cayleyMobius • halfPlaneBoundaryPoint z)
  simp only [mul_smul, inv_smul_smul]

/-- A genuine deck matrix of the original projection is an element of the
original disc group after the actual Cayley conjugation. -/
theorem HyperbolicSurfaceModel.cayley_conjugate_mem_group_of_deck
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hdeck : ∀ z : ℍ, M.halfPlaneCover (A • z) = M.halfPlaneCover z) :
    cayleyMobius * realSLMobius A * cayleyMobius⁻¹ ∈ M.group := by
  let D := unitDiscMobiusInvariantDomain M.group M.invariant
  let : MulAction M.group extendedUnitDisc := mobiusDomainAction D
  let : ContinuousConstSMul M.group extendedUnitDisc := mobiusDomainContinuousConstSMul D
  let E := periodDiscCoordinate
  let z₀ : ℍ := ⟨Complex.I, by simp⟩
  let z₁ : ℍ := ⟨1 + Complex.I, by simp⟩
  let z₂ : ℍ := ⟨2 + Complex.I, by simp⟩
  have hq : mobiusDomainProjection D (E (A • z₀)) = mobiusDomainProjection D (E z₀) :=
    M.homeomorph.symm.injective (hdeck z₀)
  obtain ⟨g, hg⟩ := Quotient.exact hq
  have heq : (fun z : ℍ => g • E z) = (fun z : ℍ => E (A • z)) := by
    apply M.discCover_covering.eq_of_comp_eq
      ((continuous_const_smul g).comp E.continuous)
      (E.continuous.comp (continuous_const_smul A)) ?_ z₀ hg
    funext z
    calc
      M.discCover (g • E z) = M.discCover (E z) :=
        congrArg M.homeomorph.symm (mobiusDomainProjection_smul D g (E z))
      _ = M.discCover (E (A • z)) := (hdeck z).symm
  have h01 : z₀ ≠ z₁ := by
    intro h
    have hh := congrArg (fun z : ℍ => (z : ℂ).re) h
    norm_num [z₀, z₁] at hh
  have h02 : z₀ ≠ z₂ := by
    intro h
    have hh := congrArg (fun z : ℍ => (z : ℂ).re) h
    norm_num [z₀, z₂] at hh
  have h12 : z₁ ≠ z₂ := by
    intro h
    have hh := congrArg (fun z : ℍ => (z : ℂ).re) h
    norm_num [z₁, z₂] at hh
  have hd : TripleDistinct (E z₀).val (E z₁).val (E z₂).val :=
    ⟨fun h => h01 (E.injective (Subtype.ext h)),
      fun h => h02 (E.injective (Subtype.ext h)),
      fun h => h12 (E.injective (Subtype.ext h))⟩
  have hagree (z : ℍ) :
      (cayleyMobius * realSLMobius A * cayleyMobius⁻¹).val (E z).val =
        g.val.val (E z).val :=
    (periodDiscCoordinate_smul A z).symm.trans
      (congrArg Subtype.val (congrFun heq z).symm)
  have hm := mobius_eq_of_agree_triple
    (cayleyMobius * realSLMobius A * cayleyMobius⁻¹) g.val
    (E z₀).val (E z₁).val (E z₂).val hd (hagree z₀) (hagree z₁) (hagree z₂)
  exact hm.symm ▸ g.property

/-- An actual full-period half-plane lift is an actual full-period disc lift
for the Cayley conjugate transformation. -/
theorem OriginalClosedGeodesic.hasDiscPeriod_of_covers
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop) :
    q.HasDiscPeriod (cayleyMobius * realSLMobius A * cayleyMobius⁻¹) := by
  obtain ⟨c, hc, hp, hend⟩ := hcov
  let d : C(I, extendedUnitDisc) :=
    ⟨fun t => periodDiscCoordinate (c t),
      periodDiscCoordinate.continuous.comp hc.domRestrict⟩
  refine ⟨d, ?_, ?_⟩
  · intro t
    change M.halfPlaneCover (c t) = q.toLoop.2 t
    simpa only [Path.extend_extends'] using hp (t : ℝ) t.property
  · change (periodDiscCoordinate (c 1)).val =
      (cayleyMobius * realSLMobius A * cayleyMobius⁻¹) •
        (periodDiscCoordinate (c 0)).val
    rw [hend]
    exact periodDiscCoordinate_smul A (c 0)

/-- Every original closed geodesic has a hyperbolic full-period element in
the original disc group, together with its literal lifted period. -/
theorem OriginalClosedGeodesic.exists_hyperbolic_disc_period
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M) :
    ∃ f : M.group, MobiusHyperbolic f.val ∧ q.HasDiscPeriod f.val := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hA, ht⟩ := q.exists_actual_hyperbolic_cover hp
  let f := cayleyMobius * realSLMobius A * cayleyMobius⁻¹
  have hf : f ∈ M.group := M.cayley_conjugate_mem_group_of_deck A
    (fun z => LiZhongQC.s30a_p_smul hp hAΓ z)
  refine ⟨⟨f, hf⟩, ?_, q.hasDiscPeriod_of_covers A hcov⟩
  exact mobiusHyperbolic_conjugation_forward (realSLMobius A) cayleyMobius
    ((realSLMobius_hyperbolic_iff A hA).mpr ht)

end LowDimensionalTopology.Geometry.Surfaces
