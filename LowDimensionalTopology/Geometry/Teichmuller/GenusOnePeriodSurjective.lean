module

public import LowDimensionalTopology.Geometry.Teichmuller.GenusOnePeriodNormalization
public import LowDimensionalTopology.Geometry.Teichmuller.SourceMarking
public import LowDimensionalTopology.Geometry.Surfaces.Euclidean.OriginalTorusGeneratorMarkings

/-!
# Surjectivity of the original marked-torus period family

The existing plane-cover classification supplies a genuine torus model of the
original marked target. The original smooth positive marking has a plane lift
whose linear period displacement has positive determinant. Normalizing its two
periods gives the required upper-half-plane parameter, and the literal straight
line homotopy identifies the original marking with that normalized family.

The lift and its oriented period displacement reuse Wu Xiaobin's LiZhongQC
theorems already imported by this project, without changing the surface atlases.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Module
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.GenusOne

open Surfaces

private def basisPeriodPair (b : Basis (Fin 2) ℝ ℂ) : PeriodPair :=
  ⟨b 0, b 1, by
    have he : ![b 0, b 1] = (b : Fin 2 → ℂ) := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    exact b.linearIndependent⟩

private theorem basisPeriodPair_lattice (b : Basis (Fin 2) ℝ ℂ) :
    (basisPeriodPair b).lattice = Submodule.span ℤ (Set.range b) := by
  change Submodule.span ℤ {b 0, b 1} = Submodule.span ℤ (Set.range b)
  congr 1
  ext z
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp

/-- The actual smooth positive torus map has a genuine plane lift and an
oriented linear period displacement carrying exactly its original lattices. -/
theorem smoothTorusMap_period_displacement
    {b c : Basis (Fin 2) ℝ ℂ} (T : ComplexTorusModel b) (U : ComplexTorusModel c)
    (f : SmoothSurfaceEquiv T.surface U.surface)
    (hf : PreservesComplexOrientation T.surface.toRiemannAtlas
      U.surface.toRiemannAtlas f.toHomeomorph) :
    ∃ (F : ℂ ≃ₜ ℂ) (A : ℂ →ₗ[ℝ] ℂ),
      (∀ z : ℂ, U.projection (F z) = f.toHomeomorph (T.projection z)) ∧
      0 < LinearMap.det A ∧
      (∀ v : ℂ, v ∈ Submodule.span ℤ (Set.range b) ↔
        A v ∈ Submodule.span ℤ (Set.range c)) ∧
      ∀ z l : ℂ, l ∈ Submodule.span ℤ (Set.range b) → F (z + l) = F z + A l := by
  have hT (z w : ℂ) : T.projection z = T.projection w ↔
      z - w ∈ (basisPeriodPair b).lattice := by
    rw [basisPeriodPair_lattice]
    exact T.fiber_iff z w
  have hU (z w : ℂ) : U.projection z = U.projection w ↔
      z - w ∈ (basisPeriodPair c).lattice := by
    rw [basisPeriodPair_lattice]
    exact U.fiber_iff z w
  obtain ⟨F, hF⟩ := LiZhongQC.s24q_tq_homeo
    T.covering T.surjective hT U.covering U.surjective hU f.toHomeomorph
  have hdT :
      letI := T.surface.toRiemannAtlas.toChartedSpace
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T.projection := by
    let := T.surface.toRiemannAtlas.toChartedSpace
    let := T.surface.toRiemannAtlas.isManifold
    exact T.analytic_projection.contMDiff_ofManifold.mdifferentiable (by simp)
  have hdU :
      letI := U.surface.toRiemannAtlas.toChartedSpace
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) U.projection := by
    let := U.surface.toRiemannAtlas.toChartedSpace
    let := U.surface.toRiemannAtlas.isManifold
    exact U.analytic_projection.contMDiff_ofManifold.mdifferentiable (by simp)
  let : CompactSpace ComplexTorusCarrier := complexTorusCarrier_compact
  obtain ⟨K, _hK, hfk⟩ := f.isQCRS_of_compact hf
  obtain ⟨A, hdet, hA1, hA3, hperiod⟩ :=
    @LiZhongQC.s24q_tq_affine ComplexTorusCarrier ComplexTorusCarrier
      inferInstance T.surface.toRiemannAtlas.toChartedSpace
      inferInstance U.surface.toRiemannAtlas.toChartedSpace
      T.surface.toRiemannAtlas.isManifold U.surface.toRiemannAtlas.isManifold
      (basisPeriodPair b) (basisPeriodPair c) T.projection U.projection
      T.covering hdT hT U.covering hdU hU f.toHomeomorph
      (fun x => (hfk x).isSensePreserving) F hF
  simp only [basisPeriodPair_lattice] at hA1 hA3 hperiod
  exact ⟨F, A, hF, hdet, fun v => ⟨hA1 v, hA3 v⟩, hperiod⟩

/-- The original smooth marking into a genuine torus model is homotopic to
one normalized period marking followed by an actual biholomorphism. -/
theorem smoothTorusMap_homotopic_normalizedPeriod (τ₀ : ℍ)
    {b : Basis (Fin 2) ℝ ℂ} (U : ComplexTorusModel b)
    (f : SmoothSurfaceEquiv (normalizedTorusModel τ₀).surface U.surface)
    (hf : PreservesComplexOrientation (normalizedTorusModel τ₀).surface.toRiemannAtlas
      U.surface.toRiemannAtlas f.toHomeomorph) :
    ∃ (σ : ℍ) (e : ComplexTorusCarrier ≃ₜ ComplexTorusCarrier),
      RiemannAnalyticMap (normalizedTorusModel σ).surface.toRiemannAtlas
        U.surface.toRiemannAtlas e ∧
      ContinuousMap.Homotopic
        ((ContinuousMap.ofClass e).comp
          (ContinuousMap.ofClass (periodMarking τ₀ σ).toHomeomorph))
        (ContinuousMap.ofClass f.toHomeomorph) := by
  let T := normalizedTorusModel τ₀
  obtain ⟨F, A, hF, hdet, hΛA, hperiod⟩ :=
    smoothTorusMap_period_displacement T U f hf
  obtain ⟨σ, a, ha, hA, _hσ⟩ := positiveLinear_period_normalization τ₀ A hdet
  have hΛ (v : ℂ) : v ∈ Submodule.span ℤ (Set.range (normalizedTorusBasis σ)) ↔
      a * v ∈ Submodule.span ℤ (Set.range b) := by
    rw [periodChange_lattice_iff σ τ₀, hΛA, hA, periodChange_inverse]
  obtain ⟨e, he, _hei, hcover⟩ :=
    (normalizedTorusModel σ).affine_descends_to_analytic_homeomorph U a 0 ha hΛ
  let fm : C(ComplexTorusCarrier, ComplexTorusCarrier) :=
    ContinuousMap.ofClass f.toHomeomorph
  let gm : C(ComplexTorusCarrier, ComplexTorusCarrier) :=
    (ContinuousMap.ofClass e).comp
      (ContinuousMap.ofClass (periodMarking τ₀ σ).toHomeomorph)
  let Fc : C(ℂ, ℂ) := ⟨F, F.continuous⟩
  let Ac : C(ℂ, ℂ) := ⟨A, A.continuous_of_finiteDimensional⟩
  have hFc : U.projection ∘ Fc = fm ∘ T.projection := funext hF
  have hAc : U.projection ∘ Ac = gm ∘ T.projection := by
    funext z
    change U.projection (A z) = e ((periodMarking τ₀ σ).toHomeomorph (T.projection z))
    rw [(periodMarking_spec τ₀ σ).2, hcover, add_zero, hA]
  refine ⟨σ, e, he, ?_⟩
  apply ContinuousMap.Homotopic.symm
  apply T.homotopic_of_lift_basis_displacements U fm gm Fc Ac hFc hAc
  intro i
  have h := hperiod 0 (normalizedTorusBasis τ₀ i)
    (Submodule.subset_span (Set.mem_range_self i))
  simp only [zero_add] at h
  change F (normalizedTorusBasis τ₀ i) - F 0 = A (normalizedTorusBasis τ₀ i) - A 0
  rw [h, map_zero A, sub_zero, add_sub_cancel_left]

/-- Every original smooth-marked genus-one point is represented by its
actual normalized period marking. -/
theorem normalizedFamilyPoint_surjective (τ₀ : ℍ) :
    Function.Surjective (normalizedFamilyPoint τ₀) := by
  intro p
  induction p using Quotient.inductionOn with
  | h M =>
    let := M.surface.compactSpace
    have hgenus : HasTopologicalGenus M.carrier 1 := by
      obtain ⟨e⟩ := normalizedClosedTorus_hasGenus τ₀
      exact ⟨M.marking.toHomeomorph.symm.trans e⟩
    obtain ⟨e₀⟩ := hasTopologicalGenus_one_iff.mp hgenus
    obtain ⟨C⟩ := riemannSurface_nonempty_universalCover M.surface.toRiemannSurface
    obtain ⟨b, U, g, hg, hbij⟩ :=
      C.compact_plane_model_torus (C.plane_model_of_homeomorphic_torus e₀)
    let E := hg.toHomeomorph hbij
    let eM := SmoothSurfaceEquiv.ofConformalHomeomorph M.surface.toRiemannSurface
      U.surface E hg
    let f := M.marking.trans eM
    have hf : PreservesComplexOrientation
        (normalizedTorusModel τ₀).surface.toRiemannAtlas U.surface.toRiemannAtlas
        f.toHomeomorph :=
      (analyticHomeomorph_preservesComplexOrientation E hg).comp
        M.orientation_preserving M.marking.toHomeomorph.continuous
    obtain ⟨σ, e, he, hhom⟩ := smoothTorusMap_homotopic_normalizedPeriod τ₀ U f hf
    refine ⟨σ, (TeichmullerSpace.mk_eq_mk_iff (normalizedMarkedFamily τ₀ σ) M).mpr ?_⟩
    refine ⟨e.trans E.symm, (riemannAnalyticMap_homeomorph_symm E hg).comp he, ?_⟩
    have hback := (ContinuousMap.Homotopic.refl (ContinuousMap.ofClass E.symm)).comp hhom
    have hcancel : (ContinuousMap.ofClass E.symm).comp
        (ContinuousMap.ofClass f.toHomeomorph) = M.markingMap := by
      ext x
      exact E.symm_apply_apply (M.marking.toHomeomorph x)
    exact (congrArg (fun q : C(ComplexTorusCarrier, M.carrier) =>
      ContinuousMap.Homotopic
        ((ContinuousMap.ofClass (e.trans E.symm)).comp
          (normalizedMarkedFamily τ₀ σ).markingMap) q) hcancel).mp hback

end LowDimensionalTopology.Geometry.Teichmuller.GenusOne
