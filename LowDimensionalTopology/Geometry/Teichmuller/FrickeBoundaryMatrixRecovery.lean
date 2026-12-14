module

public import LowDimensionalTopology.Geometry.Teichmuller.FrickeBoundaryMatrixAnalytic
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalFrickeCoefficientBoundary
public import LowDimensionalTopology.Geometry.Teichmuller.AmbientFirstBookMatrices

/-!
# Recovering the actual canonical matrices from their coefficient boundary

The five real evaluations belong to the original normalized solution and
the unchanged canonical generators. The boundary conjugacy and extension
injectivity reuse Wu Xiaobin's Li-Zhong-QC-formalization, commit
1c0d5473c020b66ed5106331a38a61536760b9b2 (Apache-2.0).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane Manifold

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation LiZhongQC
open GammaMeasurableBeltrami NormalizedCoefficientTransport TeichmullerSpace

/-- The literal positive-c coordinates of a conjugated matrix are recovered
from five fixed evaluations of its actual normalized boundary map. -/
theorem bookCoordinatesFromBoundary_conjugacy
    {F : ℍ ≃ₜ ℍ} {G : ExtPlane → ExtPlane}
    (hG : IsHomeoExtension (liftToC F) upperHalf upperHalf G)
    (hGinf : G extInf = extInf) {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, G ((x : ℂ) : ExtPlane) = ((f x : ℂ) : ExtPlane))
    {M N : RealSL} (hMN : RepresentsConj F M N)
    (hcM : M 1 0 ≠ 0) (hcN : 0 < N 1 0)
    (u v : ℝ) (huv : u ≠ v)
    (hu : M 1 0 * u + M 1 1 ≠ 0) (hv : M 1 0 * v + M 1 1 ≠ 0) :
    bookCoordinatesFromBoundary (f u) (f v) (f (M 0 0 / M 1 0))
      (f ((M 0 0 * u + M 0 1) / (M 1 0 * u + M 1 1)))
      (f ((M 0 0 * v + M 0 1) / (M 1 0 * v + M 1 1))) =
        bookMatrixCoordinates N := by
  have hfinj : Function.Injective f := by
    intro x y hxy
    have he : G ((x : ℂ) : ExtPlane) = G ((y : ℂ) : ExtPlane) := by
      rw [hf, hf, hxy]
    have he' := OnePoint.coe_injective
      (hG.2.2.1 (s27t_mem_closure_real x) (s27t_mem_closure_real y) he)
    exact_mod_cast he'
  have hinfty (A : RealSL) (hc : A 1 0 ≠ 0) :
      mobiusSL (slRealToComplex A) extInf =
        (((A 0 0 / A 1 0 : ℝ) : ℂ) : ExtPlane) := by
    rw [k24_mobiusSL_real, mobiusExt_infty_of_ne (by exact_mod_cast hc)]
    simp only [Complex.ofReal_div]
  have hA : f (M 0 0 / M 1 0) = N 0 0 / N 1 0 := by
    have he := s27g_bdry_rel hG hMN s27l_mem_closure_01inf.2.2
    simp only [Function.comp_apply] at he
    rw [hinfty M hcM, hf, hGinf, hinfty N hcN.ne'] at he
    exact_mod_cast OnePoint.coe_injective he
  have hfinite (x : ℝ) (hx : M 1 0 * x + M 1 1 ≠ 0) :
      N 1 0 * f x + N 1 1 ≠ 0 ∧
        f ((M 0 0 * x + M 0 1) / (M 1 0 * x + M 1 1)) =
          (N 0 0 * f x + N 0 1) / (N 1 0 * f x + N 1 1) := by
    have hm : mobiusSL (slRealToComplex M) ((x : ℂ) : ExtPlane) =
        ((((M 0 0 * x + M 0 1) / (M 1 0 * x + M 1 1) : ℝ) : ℂ) : ExtPlane) :=
      s27g_mob_real_of hx (div_mul_cancel₀ _ hx).symm
    have he := s27g_bdry_rel hG hMN (s27t_mem_closure_real x)
    simp only [Function.comp_apply] at he
    rw [hm, hf, hf] at he
    obtain ⟨hden, hnum⟩ := s27g_mob_real_eq he.symm
    exact ⟨hden, (eq_div_iff hden).mpr hnum.symm⟩
  obtain ⟨huN, hB⟩ := hfinite u hu
  obtain ⟨hvN, hC⟩ := hfinite v hv
  rw [hA, hB, hC]
  exact bookCoordinatesFromBoundary_eq N hcN (f u) (f v)
    (fun h => huv (hfinj h)) huN hvN

namespace NormalizedCanonicalFuchsianModel

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g}
    {m n : MarkedRiemannSurface.{0, 0} R}

/-- Applying the boundary recovery to the original canonical positive-c
representatives preserves their exact handle index and a/b order. -/
theorem firstBookCoordinates_fromBoundary
    (P : NormalizedCanonicalFuchsianModel hg e m)
    (Q : NormalizedCanonicalFuchsianModel hg e n)
    {F : ℍ ≃ₜ ℍ} {G : ExtPlane → ExtPlane}
    (hG : IsHomeoExtension (liftToC F) upperHalf upperHalf G)
    (hGinf : G extInf = extInf) {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, G ((x : ℂ) : ExtPlane) = ((f x : ℂ) : ExtPlane))
    (hintertwine : ∀ (d : Edge g) (z : ℍ),
      F (P.matrices d • z) = Q.matrices d • F z)
    (i : Fin (g - 1)) (b : Fin 2)
    (u v : ℝ) (huv : u ≠ v)
    (hu : P.firstBookMatrix i b 1 0 * u + P.firstBookMatrix i b 1 1 ≠ 0)
    (hv : P.firstBookMatrix i b 1 0 * v + P.firstBookMatrix i b 1 1 ≠ 0) :
    bookCoordinatesFromBoundary (f u) (f v)
      (f (P.firstBookMatrix i b 0 0 / P.firstBookMatrix i b 1 0))
      (f ((P.firstBookMatrix i b 0 0 * u + P.firstBookMatrix i b 0 1) /
        (P.firstBookMatrix i b 1 0 * u + P.firstBookMatrix i b 1 1)))
      (f ((P.firstBookMatrix i b 0 0 * v + P.firstBookMatrix i b 0 1) /
        (P.firstBookMatrix i b 1 0 * v + P.firstBookMatrix i b 1 1))) =
      bookMatrixCoordinates (Q.firstBookMatrix i b) := by
  have hPact (z : ℍ) : P.firstBookMatrix i b • z =
      P.matrices (firstBookIndex i, b) • z := by
    rcases P.firstBookMatrix_eq_or_neg i b with h | h
    · rw [h]
    · rw [h, s27v_c_neg_smul]
  have hQact (z : ℍ) : Q.firstBookMatrix i b • z =
      Q.matrices (firstBookIndex i, b) • z := by
    rcases Q.firstBookMatrix_eq_or_neg i b with h | h
    · rw [h]
    · rw [h, s27v_c_neg_smul]
  have hR : RepresentsConj F (P.firstBookMatrix i b) (Q.firstBookMatrix i b) := by
    intro z
    rw [hQact, hPact]
    simpa only [Homeomorph.apply_symm_apply] using
      (hintertwine (firstBookIndex i, b) (F.symm z)).symm
  exact bookCoordinatesFromBoundary_conjugacy hG hGinf hf hR
    (P.firstBookMatrix_lowerLeft_pos i b).ne'
    (Q.firstBookMatrix_lowerLeft_pos i b) u v huv hu hv

end NormalizedCanonicalFuchsianModel

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    (P : NormalizedCanonicalFuchsianModel hg e (MarkedRiemannSurface.refl R))
    {Γ : Subgroup Deck} (hΓ : IsFuchsian Γ) (hfree : ActsFreely Γ)
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      IsUniformization (S := X) Γ (P.model.halfPlaneCover : ℍ → X))

/-- The unchanged native finite Fricke coordinates at the actual coefficient
point are an explicit function of five normalized-solution evaluations. -/
theorem finiteFrickeCoordinates_coefficient_boundary
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (μ : Ball Γ) (i : Fin (g - 1)) (b : Fin 2)
    (u v : ℝ) (huv : u ≠ v)
    (hu : P.firstBookMatrix i b 1 0 * u + P.firstBookMatrix i b 1 1 ≠ 0)
    (hv : P.firstBookMatrix i b 1 0 * v + P.firstBookMatrix i b 1 1 ≠ 0) :
    let f : ℝ → ℝ := fun x => (normalizedMap μ x).re
    let M := P.firstBookMatrix i b
    ambientFirstBookTriple (finiteFrickeCoordinates hA
      (coefficientProjectionBall R hg hgenus (canonicalHandleGroupPresentation g)
        hΓ hfree hp μ)) i b =
      bookCoordinatesFromBoundary (f u) (f v) (f (M 0 0 / M 1 0))
        (f ((M 0 0 * u + M 0 1) / (M 1 0 * u + M 1 1)))
        (f ((M 0 0 * v + M 0 1) / (M 1 0 * v + M 1 1))) := by
  let q := coefficientProjectionBall R hg hgenus (canonicalHandleGroupPresentation g)
    hΓ hfree hp μ
  let m := Quotient.out q
  let Q := chosenCanonicalModel hA m
  have hpoint : q = TeichmullerSpace.mk m := (Quotient.out_eq q).symm
  let := R.toRiemannAtlas.toChartedSpace
  let := m.surface.toRiemannAtlas.toChartedSpace
  obtain ⟨F, G, hN, hboundary, hintertwine⟩ :=
    exists_canonicalFrickeCoefficientBoundary R hg hgenus P hΓ hfree hp μ m Q hpoint
  obtain ⟨f, hf, _hmono, _hf0, _hf1⟩ :=
    s27g_bdry_real hN.2.1 hN.2.2.1 hN.2.2.2.1 hN.2.2.2.2
  have hreal (x : ℝ) : (normalizedMap μ x).re = f x := by
    have he := OnePoint.coe_injective ((hboundary x).symm.trans (hf x))
    simpa only [Complex.ofReal_re] using congrArg Complex.re he
  have hboundary' (x : ℝ) : G ((x : ℂ) : ExtPlane) =
      ((((normalizedMap μ x).re : ℝ) : ℂ) : ExtPlane) := by
    rw [hreal]
    exact hf x
  change ambientFirstBookTriple (finiteFrickeCoordinates hA q) i b = _
  rw [hpoint, finiteFrickeCoordinates_eq_model hA Q, ambientFirstBookTriple_model]
  exact (P.firstBookCoordinates_fromBoundary Q hN.2.1 hN.2.2.2.2
    hboundary' hintertwine i b u v huv hu hv).symm

end LowDimensionalTopology.Geometry.Teichmuller
