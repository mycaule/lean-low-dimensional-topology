module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicPrimitivity
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicDiscPeriod
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicDiscPeriod
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.IsometricCircle.BoundaryIsometricCircles

/-! The actual full half-plane stabilizer conjugates to precisely the original
disc group. Primitivity of an original simple geodesic's same full period is
therefore a statement in that original concrete group, with no new marking. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Fuchsian
open Mobius DiscreteGroups

/-- Primitivity is retained in any actual subgroup that still contains the
same element; its fixed-point stabilizers can only shrink to its own powers. -/
theorem IsPrimitive.restrict_subgroup
    {H K : Subgroup complexMobiusGroup} {f : complexMobiusGroup}
    (hf : IsPrimitive H f) (hKH : K ≤ H) (hfK : f ∈ K) : IsPrimitive K f := by
  refine ⟨hfK, ?_, hf.2.2⟩
  intro w hw
  apply Subgroup.ext
  intro g
  constructor
  · intro hg
    have hgH : g ∈ mobiusBoundaryStabilizer H w := (hf.generates w hw) ▸ hg
    exact (mem_mobiusBoundaryStabilizer K w g).mpr
      ⟨Subgroup.zpowers_le.mpr hfK hg, ((mem_mobiusBoundaryStabilizer H w g).mp hgH).2⟩
  · intro hg
    rw [hf.generates w hw]
    obtain ⟨hgK, hfix⟩ := (mem_mobiusBoundaryStabilizer K w g).mp hg
    exact (mem_mobiusBoundaryStabilizer H w g).mpr ⟨hKH hgK, hfix⟩

end LowDimensionalTopology.Geometry.Fuchsian

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups.Action

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R)

/-- A real matrix preserves the actual original covering exactly when its
actual Cayley conjugate belongs to the original disc group. -/
theorem HyperbolicSurfaceModel.cayley_conjugate_mem_group_iff_deck
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    cayleyMobius * realSLMobius A * cayleyMobius⁻¹ ∈ M.group ↔
      ∀ w : ℍ, M.halfPlaneCover (A • w) = M.halfPlaneCover w := by
  constructor
  · intro hmem w
    let D := unitDiscMobiusInvariantDomain M.group M.invariant
    let : MulAction M.group extendedUnitDisc := mobiusDomainAction D
    let g : M.group := ⟨cayleyMobius * realSLMobius A * cayleyMobius⁻¹, hmem⟩
    have he : periodDiscCoordinate (A • w) = g • periodDiscCoordinate w :=
      Subtype.ext (periodDiscCoordinate_smul A w)
    change M.discCover (periodDiscCoordinate (A • w)) = M.discCover (periodDiscCoordinate w)
    rw [he]
    exact congrArg M.homeomorph.symm (mobiusDomainProjection_smul D g (periodDiscCoordinate w))
  · exact M.cayley_conjugate_mem_group_of_deck A

/-- The full matrix stabilizer has exactly the same original projective
group after Cayley conjugation, including every actual disc-group element. -/
theorem HyperbolicSurfaceModel.cayley_conjugate_uniformization_group
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
    (hΓ : ∀ A : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      A ∈ Γ ↔ ∀ w : ℍ, M.halfPlaneCover (A • w) = M.halfPlaneCover w) :
    Actions.subgroupConjugate cayleyMobius (Γ.map realSLMobius) = M.group := by
  apply Subgroup.ext
  intro f
  rw [Actions.mem_subgroupConjugate_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨A, hA, rfl⟩ := Subgroup.mem_map.mp hg
    exact M.cayley_conjugate_mem_group_of_deck A ((hΓ A).mp hA)
  · intro hf
    have hpres : f.val '' extendedUnitDisc = extendedUnitDisc := by
      apply subset_antisymm
      · rintro x ⟨y, hy, rfl⟩
        exact M.invariant ⟨f, hf⟩ y hy
      · intro x hx
        refine ⟨f.val.symm x, M.invariant ⟨f⁻¹, M.group.inv_mem hf⟩ x hx, ?_⟩
        exact f.val.apply_symm_apply x
    obtain ⟨A, hA⟩ := discCayleyMobius_exists_of_preserves_disc f hpres
    have hAm : cayleyMobius * realSLMobius A * cayleyMobius⁻¹ ∈ M.group := by
      change discCayleyMobius A ∈ M.group
      rw [hA]
      exact hf
    have hAmem : A ∈ Γ := (hΓ A).mpr
      ((M.cayley_conjugate_mem_group_iff_deck A).mp hAm)
    exact ⟨realSLMobius A, Subgroup.mem_map.mpr ⟨A, hAmem, rfl⟩, hA⟩

/-- The actual Cayley period of a simple full-period original geodesic is
primitive in its original disc group. Surface compactness is unnecessary. -/
theorem OriginalClosedGeodesic.discPeriod_isPrimitive_of_covers
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hdeck : ∀ w : ℍ, M.halfPlaneCover (A • w) = M.halfPlaneCover w)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop) :
    IsPrimitive M.group (cayleyMobius * realSLMobius A * cayleyMobius⁻¹) := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  have hprim := q.isPrimitive_of_covers_of_circle_injective hp hq A ((hΓ A).mpr hdeck) hA ht hcov
  have hconj := (isPrimitive_conjugation_iff (Γ.map realSLMobius) (realSLMobius A) cayleyMobius).mpr hprim
  rw [M.cayley_conjugate_uniformization_group Γ hΓ] at hconj
  exact hconj

end LowDimensionalTopology.Geometry.Surfaces
