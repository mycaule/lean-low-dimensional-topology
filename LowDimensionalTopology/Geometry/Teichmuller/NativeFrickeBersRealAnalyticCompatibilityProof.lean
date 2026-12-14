module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeReferenceFrickeAnalytic
public import LowDimensionalTopology.Statements.Teichmuller.NativeFrickeBersRealAnalyticCompatibility
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Real analyticity of the original Fricke map in the original Bers atlas

At each actual marked point, its supplied canonical model gives the
reference cover. The actual analytic reference Bers map sends that point
to zero. Its harmonic inverse family has the same original Fricke vector
near zero, by normalized-lift uniqueness and positive-c matrix recovery.
The local identity is on original quotient points and uses the unchanged
model-availability and smoothing inputs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation LiZhongQC
open GammaMeasurableBeltrami NormalizedCoefficientTransport TeichmullerSpace

/-- The literal original finite Fricke map is real analytic in the same
canonical native Bers atlas, with exactly its existing explicit premises. -/
theorem nativeFrickeBersRealAnalyticCompatibility
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hΓ : IsFuchsian Γ) (hfree : ActsFreely Γ)
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})
    {e : X ≃ₜ PolygonQuotient g}
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e) :
    Unproved.Teichmuller.NativeFrickeBersRealAnalyticCompatibility
      R hg hgenus hΓ hfree hp hsmooth hA := by
  let := canonicalComplexChartedSpace R hg hgenus
    (canonicalHandleGroupPresentation g) hΓ hfree hp hsmooth
  change ContMDiff 𝓘(ℝ, Fin (3 * g - 3) → ℂ) 𝓘(ℝ, Fin (6 * g - 6) → ℝ) ω
    (finiteFrickeCoordinates hA)
  intro a
  let m₀ := Quotient.out a
  have hma : TeichmullerSpace.mk m₀ = a := Quotient.out_eq a
  let P := chosenCanonicalModel hA m₀
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let := m₀.surface.toRiemannAtlas.toChartedSpace
  let := m₀.surface.toRiemannAtlas.isManifold
  let := m₀.surface.t2Space
  let := m₀.surface.connectedSpace
  have hgenus₀ : m₀.surface.HasGenus g := by
    obtain ⟨e₀⟩ := hgenus
    exact ⟨m₀.marking.toHomeomorph.symm.trans e₀⟩
  have he₀ : IsQCRS m₀.marking.toHomeomorph :=
    m₀.marking.isQCRS_of_compact m₀.orientation_preserving
  obtain ⟨Γ₀, _hdeck, hp₀⟩ := P.model.exists_halfPlaneCover_uniformization
  have hΓ₀ : IsFuchsian Γ₀ := utm_x2_isFuchsian hp₀
  have hfree₀ : ActsFreely Γ₀ := s27g_actsFreely hp₀
  let z₀ : ℍ := ⟨Complex.I, by simp⟩
  obtain ⟨z₁, hz₁⟩ := P.model.halfPlaneCover_surjective (m₀.marking.toHomeomorph (p z₀))
  obtain ⟨w, hw, _hwz⟩ := exists_lift hp hp₀ m₀.marking.toHomeomorph z₀ z₁ hz₁
  obtain ⟨ν, M, _hν, hM, _hpM⟩ :=
    exists_native_normalization_of_given_lift hp hp₀ m₀.marking.toHomeomorph he₀ w hw
  let E := referenceChangeEquiv R m₀.surface hg hgenus hgenus₀ m₀.marking.toHomeomorph he₀
  let BC := bersCoordinates R hg hgenus (canonicalHandleGroupPresentation g) hΓ hfree hp
  let BC₀ := bersCoordinates m₀.surface hg hgenus₀
    (canonicalHandleGroupPresentation g) hΓ₀ hfree₀ hp₀
  let W := weightedLinearBersCoordinates R hg hgenus
    (canonicalHandleGroupPresentation g) hΓ hp
  let W₀ := weightedLinearBersCoordinates m₀.surface hg hgenus₀
    (canonicalHandleGroupPresentation g) hΓ₀ hp₀
  let G := givenReferenceBersMap hp hp₀ hΓ m₀.marking.toHomeomorph w hw ν M hM
  let F : (Fin (3 * g - 3) → ℂ) → (Fin (3 * g - 3) → ℂ) :=
    fun t => W₀ (G (W.symm t))
  have hdiagram (q : TeichmullerSpace.{0, 0} R) : BC₀ (E q) = F (BC q) :=
    referenceChangeEquiv_bersCoordinates R m₀.surface hg hgenus hgenus₀
      m₀.marking.toHomeomorph he₀ hΓ hΓ₀ hp hp₀ w hw ν M hM q
  have hcenter : E a = basePoint m₀.surface := by
    rw [← hma]
    exact referenceChangeEquiv_marked_center R hg hgenus m₀ hgenus₀ he₀
  have hFzero : F (BC a) = 0 := by
    rw [← hdiagram a, hcenter]
    exact bersCoordinates_basePoint m₀.surface hg hgenus₀
      (canonicalHandleGroupPresentation g) hΓ₀ hfree₀ hp₀
  have hmem : W.symm (BC a) ∈ coefficientBersImage hΓ := by
    obtain ⟨μ, hμ⟩ := coefficientProjectionBall_surjective R hg hgenus hΓ hfree hp a
    rw [← hμ]
    change W.symm (bersCoordinates R hg hgenus (canonicalHandleGroupPresentation g)
      hΓ hfree hp (coefficientProjectionBall R hg hgenus
        (canonicalHandleGroupPresentation g) hΓ hfree hp μ)) ∈ _
    rw [coefficientProjectionBall_coordinates, ContinuousLinearEquiv.symm_apply_apply]
    exact (mem_coefficientBersImage_iff_coefficient hΓ _).mpr ⟨μ, rfl⟩
  have hG := (givenReferenceBersMap_analytic_bothDirections R m₀.surface hg hgenus
    hΓ hΓ₀ hp hp₀ m₀.marking.toHomeomorph w hw ν M hM).1 _ hmem
  have hF : AnalyticAt ℂ F (BC a) :=
    (W₀.toContinuousLinearMap.analyticAt _).comp
      (hG.comp (W.symm.toContinuousLinearMap.analyticAt (BC a)))
  have hFreal : ContDiffAt ℝ ω F (BC a) := hF.restrictScalars.contDiffAt
  have hBC : ContMDiff 𝓘(ℝ, Fin (3 * g - 3) → ℂ)
      𝓘(ℝ, Fin (3 * g - 3) → ℂ) ω BC :=
    contMDiff_isOpenEmbedding (canonicalBersCoordinates_isOpenEmbedding
      R hg hgenus (canonicalHandleGroupPresentation g) hΓ hfree hp hsmooth)
  have hinner : ContMDiffAt 𝓘(ℝ, Fin (3 * g - 3) → ℂ)
      𝓘(ℝ, Fin (3 * g - 3) → ℂ) ω (fun q => F (BC q)) a :=
    hFreal.contMDiffAt.comp a (hBC a)
  let H : (Fin (3 * g - 3) → ℂ) → (Fin (6 * g - 6) → ℝ) := fun t =>
    finiteFrickeCoordinates hA (E.symm
      (coefficientProjection m₀.surface hg hgenus₀ (canonicalHandleGroupPresentation g)
        hΓ₀ hfree₀ hp₀ (BersWeighted.ahlforsWeill (W₀.symm t))))
  have hH : ContDiffAt ℝ ω H 0 :=
    finiteFrickeCoordinates_reference_harmonic_contDiffAt_zero
      R hg hgenus m₀ hgenus₀ he₀ P hΓ₀ hfree₀ hp₀ hA
  have hcomp : ContMDiffAt 𝓘(ℝ, Fin (3 * g - 3) → ℂ)
      𝓘(ℝ, Fin (6 * g - 6) → ℝ) ω (fun q => H (F (BC q))) a :=
    hH.contMDiffAt.comp_of_eq hinner hFzero
  apply hcomp.congr_of_eventuallyEq
  have hopen : IsOpen {t : Fin (3 * g - 3) → ℂ | ‖W₀.symm t‖ < 1 / 2} :=
    isOpen_lt W₀.symm.continuous.norm continuous_const
  have hzero : F (BC a) ∈ {t : Fin (3 * g - 3) → ℂ | ‖W₀.symm t‖ < 1 / 2} := by
    have hWzero : W₀.symm (0 : Fin (3 * g - 3) → ℂ) =
        (0 : BersWeighted.Automorphic Γ₀) := W₀.symm.map_zero
    change ‖W₀.symm (F (BC a))‖ < 1 / 2
    rw [hFzero, hWzero, norm_zero]
    norm_num
  filter_upwards [hinner.continuousAt.preimage_mem_nhds (hopen.mem_nhds hzero)] with q hq
  have hcoords : BC₀
      (coefficientProjection m₀.surface hg hgenus₀ (canonicalHandleGroupPresentation g)
        hΓ₀ hfree₀ hp₀ (BersWeighted.ahlforsWeill (W₀.symm (F (BC q))))) = F (BC q) := by
    dsimp only [BC₀]
    rw [coefficientProjection_coordinates, BersWeighted.automorphicProjection_ahlforsWeill
      hΓ₀ _ hq]
    exact W₀.apply_symm_apply _
  have hpoint :
      coefficientProjection m₀.surface hg hgenus₀ (canonicalHandleGroupPresentation g)
        hΓ₀ hfree₀ hp₀ (BersWeighted.ahlforsWeill (W₀.symm (F (BC q)))) = E q :=
    bersCoordinates_injective m₀.surface hg hgenus₀
      (canonicalHandleGroupPresentation g) hΓ₀ hfree₀ hp₀
      (hcoords.trans (hdiagram q).symm)
  change finiteFrickeCoordinates hA q = finiteFrickeCoordinates hA (E.symm _)
  rw [hpoint, E.symm_apply_apply]

end LowDimensionalTopology.Geometry.Teichmuller
