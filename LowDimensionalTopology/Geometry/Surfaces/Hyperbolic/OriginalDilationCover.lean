module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardDilationFunnel
public import LowDimensionalTopology.Geometry.Fuchsian.Axis.CyclicAxisFundamentalDomains
public import LowDimensionalTopology.Geometry.Fuchsian.FundamentalDomain.GeometricFuchsianCharts

/-! A genuine positive projective normal form of the original whole group
produces exact dilation fibers in a prescribed actual SL covering coordinate. -/

public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups.Action

/-- The actual full covering fibers are exactly the original projective
group orbits in the original Cayley coordinates. -/
theorem HyperbolicSurfaceModel.halfPlaneCover_eq_iff_disc_group
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (z w : ℍ) :
    M.halfPlaneCover z = M.halfPlaneCover w ↔
      ∃ g ∈ M.group, g.val (cayleyMobius.val (halfPlaneBoundaryPoint z)) =
        cayleyMobius.val (halfPlaneBoundaryPoint w) := by
  let D := unitDiscMobiusInvariantDomain M.group M.invariant
  let : MulAction M.group extendedUnitDisc := mobiusDomainAction D
  let E : ℍ ≃ₜ extendedUnitDisc := cayleyHomeomorph.trans discFiniteHomeomorph.symm
  have hEcoe (v : ℍ) : (E v).val = cayleyMobius.val (halfPlaneBoundaryPoint v) := by
    have he := discFiniteHomeomorph_symm_coe (halfPlaneToDisc v)
    change (E v).val = cayleyMobius.val (((v : ℂ) : ExtendedComplex))
    rw [cayleyMobius_apply, extendedCayley_halfPlane]
    exact he
  constructor
  · intro h
    change M.homeomorph.symm (mobiusDomainProjection D (E z)) =
      M.homeomorph.symm (mobiusDomainProjection D (E w)) at h
    obtain ⟨g, hg⟩ := Quotient.exact (M.homeomorph.symm.injective h.symm)
    refine ⟨g.val, g.property, ?_⟩
    have hh := congrArg Subtype.val hg
    change g.val.val (E z).val = (E w).val at hh
    simpa only [hEcoe] using hh
  · rintro ⟨g, hg, h⟩
    let a : M.group := ⟨g, hg⟩
    have he : a • E z = E w := by
      apply Subtype.ext
      change g.val (E z).val = (E w).val
      simpa only [hEcoe] using h
    change M.homeomorph.symm (mobiusDomainProjection D (E z)) =
      M.homeomorph.symm (mobiusDomainProjection D (E w))
    have hquot : mobiusDomainProjection D (E w) = mobiusDomainProjection D (E z) :=
      Quotient.sound ⟨a, he⟩
    exact congrArg M.homeomorph.symm hquot.symm

private theorem conjugate_cyclic_orbit
    (H : Subgroup complexMobiusGroup) (q f : complexMobiusGroup)
    (hH : Actions.subgroupConjugate q H = Subgroup.zpowers f)
    (x y : ExtendedComplex) :
    (∃ g ∈ H, g • x = y) ↔ ∃ n : ℤ, f ^ n • (q • x) = q • y := by
  constructor
  · rintro ⟨g, hg, hxy⟩
    have hc : q * g * q⁻¹ ∈ Subgroup.zpowers f := by
      rw [← hH]
      exact (Actions.mem_subgroupConjugate_iff _ _ _).mpr ⟨g, hg, rfl⟩
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hc
    refine ⟨n, ?_⟩
    rw [hn]
    simpa only [mul_smul, inv_smul_smul] using congrArg (fun z => q • z) hxy
  · rintro ⟨n, hn⟩
    have hc : f ^ n ∈ Actions.subgroupConjugate q H := by
      rw [hH]
      exact (Subgroup.zpowers f).zpow_mem (Subgroup.mem_zpowers f) n
    obtain ⟨g, hg, he⟩ := (Actions.mem_subgroupConjugate_iff _ _ _).mp hc
    refine ⟨g, hg, ?_⟩
    apply (MulAction.injective q)
    rw [← he] at hn
    simpa only [mul_smul, inv_smul_smul] using hn

private theorem exp_half_dilation_power (l : ℝ) (n : ℤ) :
    ((Real.exp (l / 2) : ℂ) ^ 2) ^ n = (Real.exp ((n : ℝ) * l) : ℂ) := by
  have hs : Real.exp (l / 2) ^ 2 = Real.exp l := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [← Complex.ofReal_pow, hs, Complex.ofReal_exp, Complex.ofReal_exp,
    Complex.ofReal_mul, Complex.ofReal_intCast, Complex.exp_int_mul]

/-- An actual projective normalization of the whole original group gives
the precise same-cover dilation fibers. The SL coordinate is proved to
realize the specified projective chart, so its selected side is retained. -/
theorem HyperbolicSurfaceModel.exists_SL_dilation_fibers
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (q : complexMobiusGroup)
    (hq : q.val '' extendedUnitDisc = openHalfPlaneSet)
    (l : ℝ) (hgroup : Actions.subgroupConjugate q M.group = Subgroup.zpowers (stableAxisDilation l)) :
    ∃ B : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      (∀ z : ℍ, halfPlaneBoundaryPoint (B • z) =
        q.val (cayleyMobius.val (halfPlaneBoundaryPoint z))) ∧
      ∀ z w : ℍ, M.halfPlaneCover z = M.halfPlaneCover w ↔
        ∃ n : ℤ, ((B • w : ℍ) : ℂ) =
          ((Real.exp (l / 2) : ℂ) ^ 2) ^ n * ((B • z : ℍ) : ℂ) := by
  have hpres : (q * cayleyMobius).val '' openHalfPlaneSet = openHalfPlaneSet := by
    change (q.val ∘ cayleyMobius.val) '' openHalfPlaneSet = _
    rw [Set.image_comp, cayleyMobius_image_openHalfPlane, hq]
  obtain ⟨B, hB⟩ := mobius_preserves_halfPlane_exists_SL (q * cayleyMobius) hpres
  have hcoord (z : ℍ) : halfPlaneBoundaryPoint (B • z) =
      q.val (cayleyMobius.val (halfPlaneBoundaryPoint z)) := by
    change (((B • z : ℍ) : ℂ) : ExtendedComplex) = _
    rw [← realSLMobius_action, hB]
    rfl
  refine ⟨B, hcoord, fun z w => ?_⟩
  rw [M.halfPlaneCover_eq_iff_disc_group]
  have hh := conjugate_cyclic_orbit M.group q (stableAxisDilation l) hgroup
    (cayleyMobius.val (halfPlaneBoundaryPoint z)) (cayleyMobius.val (halfPlaneBoundaryPoint w))
  change (∃ g : complexMobiusGroup, g ∈ M.group ∧
    g • (cayleyMobius.val (halfPlaneBoundaryPoint z)) =
      cayleyMobius.val (halfPlaneBoundaryPoint w)) ↔ _
  rw [hh]
  apply exists_congr
  intro n
  change (stableAxisDilation l ^ n).val
      (q.val (cayleyMobius.val (halfPlaneBoundaryPoint z))) =
      q.val (cayleyMobius.val (halfPlaneBoundaryPoint w)) ↔ _
  rw [← hcoord, ← hcoord]
  change (stableAxisDilation l ^ n).val ((B • z : ℍ) : ℂ) =
      (((B • w : ℍ) : ℂ) : ExtendedComplex) ↔ _
  rw [stableAxisDilation_zpow_coe, OnePoint.coe_injective.eq_iff, exp_half_dilation_power]
  exact eq_comm

end LowDimensionalTopology.Geometry.Surfaces
