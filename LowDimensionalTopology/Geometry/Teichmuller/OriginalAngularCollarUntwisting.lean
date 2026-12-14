/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses existing credited LiZhongQC same-dilatation conformal comparison,
Apache-2.0; see THIRD_PARTY_NOTICES.md.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCollarCoefficient
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalSignedAngularMarkedPath
public import LowDimensionalTopology.Geometry.Teichmuller.DomainMeasurableBeltrami

/-! The actual canonical angular solution becomes conformal on the whole
canonical cuff collar after the literal elementary angular untwisting.
Both maps have their actual spatial dilatations, and the comparison is
between those same maps, using the proved full raw coefficient identity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- The original full canonical cuff strip, as an actual open plane domain. -/
def normalizedCanonicalCollarPlane (s : ℝ) : Set ℂ :=
  ((↑) : ℍ → ℂ) '' hCanonicalRegion (hLogDilationSL s)

theorem normalizedCanonicalCollarPlane_isOpen (s : ℝ) :
    IsOpen (normalizedCanonicalCollarPlane s) := by
  apply UpperHalfPlane.isOpenEmbedding_coe.isOpenMap
  rw [hCanonicalRegion_logDilation]
  exact isOpen_lt ((continuous_const.mul UpperHalfPlane.continuous_re).abs)
    UpperHalfPlane.continuous_im

theorem normalizedCanonicalCollarPlane_subset_upperHalf (s : ℝ) :
    normalizedCanonicalCollarPlane s ⊆ LiZhongQC.upperHalf := by
  rintro z ⟨w, _hw, rfl⟩
  exact w.im_pos

/-- Any actual QC solution with this raw coefficient differs on the
whole canonical collar from the literal elementary twist by an actual
conformal embedding. Only its genuine dilatation identity is used. -/
theorem normalizedAngular_solution_conformal_after_elementary_untwisting
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Γ : Subgroup Deck} {p : ℍ → X} (hp : LiZhongQC.IsUniformization Γ p)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hA : A ∈ Γ)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (hfib : ∀ z ∈ hCanonicalRegion A, ∀ w ∈ hCanonicalRegion A,
      p z = p w ↔ ∃ n : ℤ, w = A ^ n • z)
    (t : ℝ) (G : ℂ → ℂ) {K : ℝ} (hG : LiZhongQC.IsKQC G LiZhongQC.upperHalf K)
    (hμ : LiZhongQC.complexDilatation G =ᵐ[volume.restrict LiZhongQC.upperHalf]
      rightCosetCoefficientSum (canonicalBandWidth s hs)
        (Γ.map (MulAut.conj Q).toMonoidHom) s t) :
    let U := normalizedCanonicalCollarPlane s
    let W := elementaryMapPlane (canonicalBandWidth s hs) t
    LiZhongQC.IsConformalOnto (G ∘ Function.invFunOn W U) (W '' U) (G '' U) := by
  let θ := canonicalBandWidth s hs
  let U := normalizedCanonicalCollarPlane s
  let W := elementaryMapPlane θ t
  have hU := normalizedCanonicalCollarPlane_isOpen s
  have hUH := normalizedCanonicalCollarPlane_subset_upperHalf s
  obtain ⟨_hk0, _hk1, _hK, hW, hτ, _hτbound⟩ := elementaryMap_actual_qc_and_coefficient θ t
  have hμU := ae_restrict_of_ae_restrict_of_subset hUH hμ
  have hτU := ae_restrict_of_ae_restrict_of_subset hUH hτ
  have he : LiZhongQC.complexDilatation G =ᵐ[volume.restrict U]
      LiZhongQC.complexDilatation W := by
    filter_upwards [hμU, hτU, ae_restrict_mem hU.measurableSet] with z hgz hwz hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [hgz, normalizedAngular_coefficient_eq_elementary_on_canonical_strip
      hp A Q s hs hA hQA hfib t w hw, hwz]
    split_ifs with hwpos
    · rfl
    · exact (hwpos w.im_pos).elim
  exact LiZhongQC.s27u_b_conformal_of_dilatation_eq
    (LiZhongQC.nx_isKQC_restrict hW hU hUH) (LiZhongQC.nx_isKQC_restrict hG hU hUH) he

/-- The same actual normalized symmetric solution associated with every
prescribed simple original cuff frame has this conformal untwisting, at
every real parameter. Its existence and actual coefficient bound are
derived from the original cuff; no QC-solution certificate is supplied. -/
theorem originalCuff_canonical_solution_conformal_on_collar
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hA : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) (t : ℝ) :
    let θ := canonicalBandWidth s hs
    let ΓQ := Γ.map (MulAut.conj Q).toMonoidHom
    let U := normalizedCanonicalCollarPlane s
    let W := elementaryMapPlane θ t
    let G := LiZhongQC.s27u_fSym (rightCosetCoefficientSum θ ΓQ s t)
    LiZhongQC.IsConformalOnto (G ∘ Function.invFunOn W U) (W '' U) (G '' U) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  let ΓQ := Γ.map (MulAut.conj Q).toMonoidHom
  let θ := canonicalBandWidth s hs
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  have hpQ : LiZhongQC.IsUniformization ΓQ pQ := LiZhongQC.adjustProjection_isUniformization hp Q
  let : Countable ΓQ := (LiZhongQC.h36p_countable (LiZhongQC.utm_x2_isFuchsian hpQ)).to_subtype
  obtain ⟨μ, _hzero, hμ⟩ := exists_continuous_angular_ball_curve θ ΓQ s
    (LiZhongQC.utm_x2_isFuchsian hpQ)
    (originalCuff_angular_one_support_of_covers q hq hp A Q s hs hA hcov hQA)
  have hraw := (domain_isBeltramiCoeff_congr_ae (hμ t)).mp
    (GammaMeasurableBeltrami.planeRepresentative_isBeltramiCoeff (μ t).val.val)
  obtain ⟨_himage, _hreal, _hconj, hG, hcoeff⟩ := LiZhongQC.s27u_fSym_upperHalf
    (norm_nonneg (μ t).val.val) (GammaMeasurableBeltrami.Ball.norm_lt_one (μ t)) hraw
  exact normalizedAngular_solution_conformal_after_elementary_untwisting hp A Q s hs hA hQA
    (originalCuff_canonical_fibers_of_covers q hq hp A hA hcov) t _ hG hcoeff

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
