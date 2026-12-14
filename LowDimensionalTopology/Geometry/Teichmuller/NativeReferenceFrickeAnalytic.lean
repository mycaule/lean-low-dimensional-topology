module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeFiniteFrickeAnalytic
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalFrickeReferenceBoundary

/-!
# The original Fricke vector in the actual reference harmonic family

Changing the reference uses the supplied marked point itself and the
proved inverse-precomposition equivalence. The original `hA` vector is
retained under the exact normalized-boundary identity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation LiZhongQC
open GammaMeasurableBeltrami NormalizedCoefficientTransport TeichmullerSpace

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g} (m₀ : MarkedRiemannSurface.{0, 0} R)
    (hgenus₀ : m₀.surface.HasGenus g)
    (he₀ : let := R.toRiemannAtlas.toChartedSpace
      let := m₀.surface.toRiemannAtlas.toChartedSpace; IsQCRS m₀.marking.toHomeomorph)

/-- Changing reference to the actual marked target sends that same marked
point to the identity marking of the target surface. -/
theorem referenceChangeEquiv_marked_center :
    referenceChangeEquiv R m₀.surface hg hgenus hgenus₀ m₀.marking.toHomeomorph he₀
      (TeichmullerSpace.mk m₀) = basePoint m₀.surface := by
  let := R.toRiemannAtlas.toChartedSpace
  let := m₀.surface.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := m₀.surface.toRiemannAtlas.isManifold
  apply toSource_injective m₀.surface
  rw [toSource_referenceChangeEquiv, toSource_mk, toSource_basePoint]
  apply Quot.sound
  refine ⟨Homeomorph.refl m₀.carrier, isBiholomorphic_id, ?_⟩
  change ContinuousMap.Homotopic
    (ContinuousMap.ofClass ((m₀.marking.toHomeomorph.symm.trans m₀.marking.toHomeomorph).trans
      (Homeomorph.refl m₀.carrier))) (ContinuousMap.ofClass (Homeomorph.refl m₀.carrier))
  have hmark :
      ContinuousMap.ofClass ((m₀.marking.toHomeomorph.symm.trans m₀.marking.toHomeomorph).trans
        (Homeomorph.refl m₀.carrier)) = ContinuousMap.ofClass (Homeomorph.refl m₀.carrier) := by
    ext y
    exact m₀.marking.toHomeomorph.apply_symm_apply y
  rw [hmark]

variable (P : NormalizedCanonicalFuchsianModel hg e m₀)
    {Γ : Subgroup Deck} (hΓ : IsFuchsian Γ) (hfree : ActsFreely Γ)
    (hp : let := m₀.surface.toRiemannAtlas.toChartedSpace;
      IsUniformization Γ P.model.halfPlaneCover)

/-- At the reference origin the unchanged original finite Fricke vector
is real analytic on the actual inverse-reference harmonic family. -/
theorem finiteFrickeCoordinates_reference_harmonic_contDiffAt_zero
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e) :
    ContDiffAt ℝ ω (fun t : Fin (3 * g - 3) → ℂ =>
      finiteFrickeCoordinates hA
        ((referenceChangeEquiv R m₀.surface hg hgenus hgenus₀ m₀.marking.toHomeomorph he₀).symm
          (coefficientProjection m₀.surface hg hgenus₀ (canonicalHandleGroupPresentation g)
            hΓ hfree hp (BersWeighted.ahlforsWeill
              ((weightedLinearBersCoordinates m₀.surface hg hgenus₀
                (canonicalHandleGroupPresentation g) hΓ hp).symm t))))) 0 := by
  let L := weightedLinearBersCoordinates m₀.surface hg hgenus₀
    (canonicalHandleGroupPresentation g) hΓ hp
  let f := nativeFiniteHarmonicBoundaryValue m₀.surface hp hg hgenus₀ hΓ
  let E := referenceChangeEquiv R m₀.surface hg hgenus hgenus₀ m₀.marking.toHomeomorph he₀
  apply contDiffAt_of_ambientFirstBookTriple
  intro i b
  let M := P.firstBookMatrix i b
  have hc : M 1 0 ≠ 0 := (P.firstBookMatrix_lowerLeft_pos i b).ne'
  let u := (1 - M 1 1) / M 1 0
  let v := (2 - M 1 1) / M 1 0
  have hu1 : M 1 0 * u + M 1 1 = 1 := by
    dsimp only [u]
    rw [mul_div_cancel₀ _ hc, sub_add_cancel]
  have hv2 : M 1 0 * v + M 1 1 = 2 := by
    dsimp only [v]
    rw [mul_div_cancel₀ _ hc, sub_add_cancel]
  have hu : M 1 0 * u + M 1 1 ≠ 0 := by rw [hu1]; norm_num
  have hv : M 1 0 * v + M 1 1 ≠ 0 := by rw [hv2]; norm_num
  have huv : u ≠ v := by
    intro h
    have he := congrArg (fun z => M 1 0 * z + M 1 1) h
    rw [hu1, hv2] at he
    norm_num at he
  obtain ⟨hAB, hAC, hCB⟩ := bookCoordinatesFromBoundary_nondegenerate M hc u v huv hu hv
  let A := M 0 0 / M 1 0
  let B := (M 0 0 * u + M 0 1) / (M 1 0 * u + M 1 1)
  let C := (M 0 0 * v + M 0 1) / (M 1 0 * v + M 1 1)
  have hf (x : ℝ) : ContDiffAt ℝ ω (fun t => f t x) 0 :=
    nativeFiniteHarmonicBoundaryValue_contDiffAt_zero m₀.surface hp hg hgenus₀ hΓ x
  have hz (x : ℝ) : f 0 x = x :=
    nativeFiniteHarmonicBoundaryValue_zero m₀.surface hp hg hgenus₀ hΓ x
  have htriple := contDiffAt_bookCoordinatesFromBoundary
    (hf u) (hf v) (hf A) (hf B) (hf C)
    (by simpa only [hz] using hAB) (by simpa only [hz] using hAC)
    (by simpa only [hz] using sub_ne_zero.mpr huv.symm)
    (by simpa only [hz] using hCB)
  apply htriple.congr_of_eventuallyEq
  have hopen : IsOpen {t : Fin (3 * g - 3) → ℂ | ‖L.symm t‖ < 1 / 2} :=
    isOpen_lt L.symm.continuous.norm continuous_const
  have hLzero : L.symm (0 : Fin (3 * g - 3) → ℂ) = (0 : BersWeighted.Automorphic Γ) :=
    L.symm.map_zero
  have hzero : (0 : Fin (3 * g - 3) → ℂ) ∈ {t | ‖L.symm t‖ < 1 / 2} := by
    change ‖L.symm (0 : Fin (3 * g - 3) → ℂ)‖ < 1 / 2
    rw [hLzero, norm_zero]
    norm_num
  filter_upwards [hopen.mem_nhds hzero] with t ht
  let ν := nativeWeilPeterssonHarmonicParameter m₀.surface hp hg hgenus₀ hΓ t ht
  have hproj : coefficientProjection m₀.surface hg hgenus₀ (canonicalHandleGroupPresentation g)
      hΓ hfree hp (BersWeighted.ahlforsWeill (L.symm t)) =
      coefficientProjectionBall m₀.surface hg hgenus₀ (canonicalHandleGroupPresentation g)
        hΓ hfree hp ν := coefficientProjection_ball m₀.surface hg hgenus₀ hΓ hfree hp ν
  change ambientFirstBookTriple (finiteFrickeCoordinates hA
    (E.symm (coefficientProjection m₀.surface hg hgenus₀ (canonicalHandleGroupPresentation g)
      hΓ hfree hp (BersWeighted.ahlforsWeill (L.symm t))))) i b = _
  rw [hproj, finiteFrickeCoordinates_reference_coefficient_boundary R hg hgenus m₀ hgenus₀ he₀
    P hΓ hfree hp hA ν i b u v huv hu hv]
  dsimp only
  simp only [f,
    nativeFiniteHarmonicBoundaryValue_eq_normalizedMap m₀.surface hp hg hgenus₀ hΓ t ht]
  rfl

end LowDimensionalTopology.Geometry.Teichmuller
