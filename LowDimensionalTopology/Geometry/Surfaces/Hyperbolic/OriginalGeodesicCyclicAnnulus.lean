module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalGeodesicCyclicCore
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.CoveredLoops
public import LowDimensionalTopology.Geometry.Fuchsian.Displacement.EllipticFree.EllipticFreeDisplacementBounds

/-!
# The conformal modulus of the original full-period cylinder

The existing annulus coordinate for the entire actual cyclic quotient has
outer radius determined by the translation length of its generator. The
original full-period length identifies that radius and its conformal modulus.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace LowDimensionalTopology.Geometry.Surfaces

open Hyperbolic Mobius

/-- The whole actual cyclic quotient has the normalized annulus modulus
specified by the full native length of the original covered geodesic. -/
theorem OriginalClosedGeodesic.cyclic_annulus_of_covers
    {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hAΓ : A ∈ Γ)
    (hA : realSLMobius A ≠ 1) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (f : M.group) (hf : f.val = cayleyMobius * realSLMobius A * cayleyMobius⁻¹) :
    let r := Real.exp (2 * Real.pi ^ 2 / q.length.toReal)
    Real.log r / (2 * Real.pi) = Real.pi / q.length.toReal ∧
    ∃ hr : 1 < r, ∃ e : MobiusDomainQuotient (M.cyclicQuotientDomain f) ≃ₜ
        LiZhongQC.annulus 1 r,
      RiemannAnalyticMap (M.cyclicQuotientSurface f).toRiemannAtlas
        (roundAnnulusSurface r hr).toRiemannAtlas e := by
  let N := M.cyclicQuotientModel f
  have hfh : MobiusHyperbolic f.val := by
    rw [hf]
    exact mobiusHyperbolic_conjugation_forward (realSLMobius A) cayleyMobius
      ((realSLMobius_hyperbolic_iff A hA).mpr ht)
  obtain ⟨B, _Q, lam, hlam, e, hB, he, hlength, _hcoord⟩ :=
    N.annulusHomeomorph_of_hyperbolic_cyclic_group f.val hfh rfl
  have hBA : realSLMobius B = realSLMobius A := by
    rw [hB, hf]
    group
  have hBh : MobiusHyperbolic (realSLMobius B) := by
    rw [hBA]
    exact (realSLMobius_hyperbolic_iff A hA).mpr ht
  have hBsq : 4 < (Matrix.trace B.val) ^ 2 :=
    (realSLMobius_hyperbolic_iff B hBh.1.1).mp hBh
  have hBsource : LiZhongQC.IsHyperbolic B := by
    rw [Matrix.trace_fin_two] at hBsq
    change 2 < |B 0 0 + B 1 1|
    nlinarith [sq_abs (B 0 0 + B 1 1), abs_nonneg (B 0 0 + B 1 1)]
  have hL : Real.log (lam ^ 2) = q.length.toReal := by
    calc
      Real.log (lam ^ 2) = LiZhongQC.translationLength B := hlength
      _ = hTranslationLength (hSLIsometry B) :=
        liZhong_translationLength_eq_native B hBsource
      _ = hTranslationLength (hSLIsometry A) :=
        congrArg hTranslationLength (Fuchsian.hSLIsometry_eq_of_realSLMobius_eq B A hBA)
      _ = q.length.toReal := by
        rw [q.length_eq_translationLength_of_covers hp A hAΓ ht hcov,
          ENNReal.toReal_ofReal (hHyperbolic_translationLength_pos A hA ht).le]
  have hradius : dilationAnnulusRadius lam =
      Real.exp (2 * Real.pi ^ 2 / q.length.toReal) := by
    rw [dilationAnnulusRadius, hL]
  constructor
  · rw [Real.log_exp]
    field_simp [Real.pi_ne_zero, q.length_toReal_pos.ne']
  · have hex : ∃ hr : 1 < dilationAnnulusRadius lam,
        ∃ e : MobiusDomainQuotient (M.cyclicQuotientDomain f) ≃ₜ
        LiZhongQC.annulus 1 (dilationAnnulusRadius lam),
        RiemannAnalyticMap (M.cyclicQuotientSurface f).toRiemannAtlas
          (roundAnnulusSurface (dilationAnnulusRadius lam) hr).toRiemannAtlas e :=
      ⟨dilationAnnulusRadius_one_lt hlam, e, he⟩
    have heq := congrArg (fun r : ℝ => ∃ hr : 1 < r,
      ∃ e : MobiusDomainQuotient (M.cyclicQuotientDomain f) ≃ₜ LiZhongQC.annulus 1 r,
        RiemannAnalyticMap (M.cyclicQuotientSurface f).toRiemannAtlas
          (roundAnnulusSurface r hr).toRiemannAtlas e) hradius
    exact heq.mp hex

end LowDimensionalTopology.Geometry.Surfaces
