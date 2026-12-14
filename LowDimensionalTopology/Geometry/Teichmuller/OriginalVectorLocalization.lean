module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalMetricGreenVectorCoordinates
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalVectorChartVariation

/-!
# Localizing a native vector field in one original chart

The real and imaginary coordinate components use the existing compact
scalar localization. The resulting chart-supported variation has the
weighted original native vector as its velocity in every original chart.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.OriginalVectorVariation

open Surfaces OriginalMetricGreen
universe u
variable {X : Type u} [TopologicalSpace X]

/-- The two existing real localizations, assembled as one plane field. -/
def localizePlaneField (e : OpenPartialHomeomorph X ℂ) (P : X → ℝ) (f : ℂ → ℂ)
    (z : ℂ) : ℂ :=
  (chartLocalize e P (fun w => (f w).re) z : ℂ) +
    (chartLocalize e P (fun w => (f w).im) z : ℂ) * Complex.I

theorem localizePlaneField_eq (e : OpenPartialHomeomorph X ℂ) (P : X → ℝ)
    (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ e.target) :
    localizePlaneField e P f z = P (e.symm z) • f z := by
  apply Complex.ext <;> simp [localizePlaneField, chartLocalize_eq e P _ hz]

theorem localizePlaneField_eq_zero (e : OpenPartialHomeomorph X ℂ) (P : X → ℝ)
    (f : ℂ → ℂ) {z : ℂ} (hz : z ∉ e.target) : localizePlaneField e P f z = 0 := by
  simp only [localizePlaneField, chartLocalize_eq_zero e P _ hz,
    Complex.ofReal_zero, zero_mul, add_zero]

theorem localizePlaneField_tsupport_subset [CompactSpace X]
    (e : OpenPartialHomeomorph X ℂ) (P : X → ℝ) (f : ℂ → ℂ)
    (hP : tsupport P ⊆ e.source) :
    tsupport (localizePlaneField e P f) ⊆ e '' tsupport P := by
  have hK : IsCompact (e '' tsupport P) :=
    (isClosed_tsupport P).isCompact.image_of_continuousOn (e.continuousOn.mono hP)
  apply closure_minimal _ hK.isClosed
  intro z hz
  have ht : z ∈ e.target := by
    by_contra ht
    exact hz (localizePlaneField_eq_zero e P f ht)
  have hp : P (e.symm z) ≠ 0 := by
    intro hp
    exact hz (by rw [localizePlaneField_eq e P f ht, hp, zero_smul])
  exact ⟨e.symm z, subset_tsupport P hp, e.right_inv ht⟩

theorem localizePlaneField_hasCompactSupport [CompactSpace X]
    (e : OpenPartialHomeomorph X ℂ) (P : X → ℝ) (f : ℂ → ℂ)
    (hP : tsupport P ⊆ e.source) : HasCompactSupport (localizePlaneField e P f) := by
  have hK : IsCompact (e '' tsupport P) :=
    (isClosed_tsupport P).isCompact.image_of_continuousOn (e.continuousOn.mono hP)
  exact hK.of_isClosed_subset (isClosed_tsupport _)
    (localizePlaneField_tsupport_subset e P f hP)

theorem localizePlaneField_contDiff [CompactSpace X]
    (e : OpenPartialHomeomorph X ℂ) (P : X → ℝ) (f : ℂ → ℂ)
    (hP : tsupport P ⊆ e.source)
    (hPc : ContDiffOn ℝ ∞ (fun z => P (e.symm z)) e.target)
    (hf : ContDiffOn ℝ ∞ f e.target) : ContDiff ℝ ∞ (localizePlaneField e P f) := by
  have hr := chartLocalize_contDiff e P (fun z => (f z).re) hP
    (hPc.mul (Complex.reCLM.contDiff.comp_contDiffOn hf))
  have hi := chartLocalize_contDiff e P (fun z => (f z).im) hP
    (hPc.mul (Complex.imCLM.contDiff.comp_contDiffOn hf))
  exact (Complex.ofRealCLM.contDiff.comp hr).add
    ((Complex.ofRealCLM.contDiff.comp hi).mul contDiff_const)

/-- A smooth weight supported in one original chart yields a genuine
variation with the weighted native velocity in every original chart. -/
theorem exists_localized_native_variation (R : ClosedRiemannSurface X)
    (e : OriginalComplexChart R.toRiemannSurface) (P : X → ℝ)
    (hP : tsupport P ⊆ e.val.source) :
    let := R.toRiemannAtlas.toChartedSpace
    let := R.toRiemannAtlas.isRealManifold
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ P →
    ∀ V : FormInterior.SmoothVectorField 𝓘(ℝ, ℂ) (M := X),
      ∃ ε : ℝ, 0 < ε ∧
        ∃ Phi : ℝ → ↥(OrientedSurfaceAut.homotopyIdentitySubgroup R),
          (∀ x, (Phi 0).val.smooth.toHomeomorph x = x) ∧
          ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
            (fun p : ℝ × X => (Phi p.1).val.smooth.toHomeomorph p.2)
            (Ioo (-ε) ε ×ˢ univ) ∧
          ∀ (c : OriginalComplexChart R.toRiemannSurface) (x : X)
              (hx : x ∈ c.val.source),
            HasDerivAt (fun t : ℝ => c.val ((Phi t).val.smooth.toHomeomorph x))
              (SmoothSurfaceEquiv.originalChartDifferentialEquiv c x hx (P x • V x)) 0 := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isRealManifold
  let := R.compactSpace
  dsimp only
  intro hPs V
  let f := vectorCoordinates R.toRiemannSurface e V
  let W := localizePlaneField e.val P f
  have hWs : ContDiff ℝ ∞ W := localizePlaneField_contDiff e.val P f hP
    (contDiffOn_scalar_in_chart R.toRiemannSurface e hPs)
    (vectorCoordinates_contDiffOn R.toRiemannSurface e V)
  have hWc : HasCompactSupport W := localizePlaneField_hasCompactSupport e.val P f hP
  have hWt : tsupport W ⊆ e.val.target := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := localizePlaneField_tsupport_subset e.val P f hP hz
    exact e.val.map_source (hP hx)
  obtain ⟨ε, hε, Phi, _hformula, hzero, hs, hv, hfix⟩ :=
    exists_original_chart_variation R e hWs hWc hWt
  refine ⟨ε, hε, Phi, hzero, hs, ?_⟩
  intro c x hc
  by_cases hx : x ∈ e.val.source
  · let D := SmoothSurfaceEquiv.originalChartDifferentialEquiv e x hx
    have hWvalue : W (e.val x) = D (P x • V x) := by
      change localizePlaneField e.val P f (e.val x) = D (P x • V x)
      rw [localizePlaneField_eq e.val P f (e.val.map_source hx), e.val.left_inv hx,
        map_smul]
      congr 1
      simp only [f, vectorCoordinates, dite_eq_left (e.val.map_source hx)]
      have hy : (⟨e.val.symm (e.val x), e.val.map_target (e.val.map_source hx)⟩ :
          e.val.source) = ⟨x, hx⟩ := Subtype.ext (e.val.left_inv hx)
      exact congrArg (fun y : e.val.source =>
        SmoothSurfaceEquiv.originalChartDifferentialEquiv e y.val y.property (V y.val)) hy
    let T : ℂ → ℂ := e.val.symm.trans c.val
    have hdom : e.val x ∈ (e.val.symm.trans c.val).source := by
      refine ⟨e.val.map_source hx, ?_⟩
      change e.val.symm (e.val x) ∈ c.val.source
      rw [e.val.left_inv hx]
      exact hc
    have hTd : DifferentiableAt ℝ T (e.val x) :=
      (R.toRiemannAtlas.compatible e.val e.property c.val c.property
        (e.val x) hdom).differentiableAt.restrictScalars ℝ
    have hT : HasFDerivAt T (fderiv ℝ T (e.val x))
        (e.val ((Phi 0).val.smooth.toHomeomorph x)) := by
      rw [hzero]
      exact hTd.hasFDerivAt
    have hcomp := hT.comp_hasDerivAt (0 : ℝ) (hv x hx)
    have hid : surfaceDifferential R.toRiemannSurface R.toRiemannSurface
        (SmoothSurfaceEquiv.refl R.toRiemannSurface) x (P x • V x) = P x • V x := by
      change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : X → X) x) (P x • V x) = _
      rw [mfderiv_id]
      rfl
    have htrans := (SmoothSurfaceEquiv.refl R.toRiemannSurface).chartDifferential_intertwines
      e c x hx hc (P x • V x)
    rw [hid] at htrans
    change fderiv ℝ T (e.val x) (D (P x • V x)) =
      SmoothSurfaceEquiv.originalChartDifferentialEquiv c x hc (P x • V x) at htrans
    rw [hWvalue, htrans] at hcomp
    have hmem : Ioo (-ε) ε ×ˢ (univ : Set X) ∈ 𝓝 ((0 : ℝ), x) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by linarith, hε⟩, mem_univ _⟩
    have hcurve : ContinuousAt (fun t : ℝ => (Phi t).val.smooth.toHomeomorph x) 0 :=
      ContinuousAt.comp (f := fun t : ℝ => (t, x)) (x := (0 : ℝ))
        (hs.contMDiffAt hmem).continuousAt (continuousAt_id.prodMk continuousAt_const)
    have hsource : (Phi 0).val.smooth.toHomeomorph x ∈ e.val.source := by
      rwa [hzero]
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [hcurve (e.val.open_source.mem_nhds hsource)] with t ht
    change c.val ((Phi t).val.smooth.toHomeomorph x) =
      c.val (e.val.symm (e.val ((Phi t).val.smooth.toHomeomorph x)))
    rw [e.val.left_inv ht]
  · have hpzero : P x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hp => hx (hP hp))
    have hxK : x ∉ e.val.symm '' tsupport W := by
      rintro ⟨z, hz, heq⟩
      exact hx (heq ▸ e.val.map_target (hWt hz))
    have heq : (fun t : ℝ => c.val ((Phi t).val.smooth.toHomeomorph x)) =
        (fun _ : ℝ => c.val x) := by
      funext t
      rw [hfix t x hxK]
    rw [heq, hpzero, zero_smul, map_zero]
    exact hasDerivAt_const (0 : ℝ) (c.val x)

end LowDimensionalTopology.Geometry.Teichmuller.OriginalVectorVariation
