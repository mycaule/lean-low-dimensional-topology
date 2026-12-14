/-
The analytic input is the attributed finite-harmonic kernel proof adapted from
TakhtajanTeo/Ch1/S7SecondVarGeneric.lean, QCVariationPlane.lean and S7Cor79.lean,
xiaodaonaoyangyang-prog/takhtajan_teo_wp, commit
8f343944cb72613d5e5b76e23e6717ee06079637 (Apache-2.0; source owners 下属1 and 下属5).
This native consumer restricts that actual kernel to its real diagonal and
uses the existing original reference-change and Hermitian pullback proofs.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeWeilPeterssonFiniteCompactKernel
public import LowDimensionalTopology.External.TakhtajanTeo.Ch1.FiniteHarmonicKernelAnalytic
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPDeformedReferenceCoefficients

/-! # Smoothness of the original Weil–Petersson coefficients

The same compact-domain integral is analytic in its independent finite complex
parameters. Its real diagonal is the unchanged original coefficient near zero.
At an arbitrary native point, the actual analytic reference change transports
the full original Hermitian tensor to the origin of its actual deformed surface.
All charts of the original atlas are the same Bers chart; no points are identified.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Metric
open scoped UpperHalfPlane Manifold ContDiff ComplexConjugate BigOperators

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces GammaMeasurableBeltrami NormalizedCoefficientTransport
open LiZhongQC TakhtajanTeo

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {Γ : Subgroup Deck} {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ p)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (hΓ : LiZhongQC.IsFuchsian Γ) (hfree : ActsFreely Γ)
    (hsmooth : Unproved.Teichmuller.QuasiconformalSmoothing.{0})

local notation "I" => Fin (3 * g - 3)
local notation "E" => I → ℂ
local notation "hP" => canonicalHandleGroupPresentation g
local notation "L" => weightedLinearBersCoordinates R hg hgenus hP hΓ hp
local notation "BC" => bersCoordinates R hg hgenus hP hΓ hfree hp
local notation "β" => coefficientProjection R hg hgenus hP hΓ hfree hp
local notation "chart" => nativeWeilPeterssonCoordinateChart R hp hg hgenus hΓ hfree hsmooth
local notation "coeff" => nativeWeilPeterssonLocalCoefficient R hp hg hgenus hΓ hfree hsmooth
local notation "U" => PartialEquiv.target (PartialHomeomorph.toPartialEquiv
  (OpenPartialHomeomorph.toPartialHomeomorph (chart (basePoint R))))

/-- The actual coefficient is real C∞ at the origin, from the real diagonal
of the analytic kernel on the same genuine compact fundamental domain. -/
private theorem nativeWeilPeterssonLocalCoefficient_contDiffAt_zero (j k : I) :
    ContDiffAt ℝ ∞ (coeff (basePoint R) j k) (0 : E) := by
  classical
  let a := nativeWeilPeterssonHalfPlaneHarmonicFrame R hp hg hgenus hΓ
  let φ : I → ℂ → ℂ := fun i z => (-1 / 2 : ℂ) *
    QuadraticBergman.uniformizedQuadratic R p
      (nativeWeilPeterssonHarmonicFrame R hp hg hgenus hΓ i) z
  have ha : ∀ i, IsHarmonicU (a i) (φ i) :=
    nativeWeilPeterssonHalfPlaneHarmonicFrame_isHarmonicU R hp hg hgenus hΓ
  obtain ⟨F, hFD, hF, hkernel, _hbound⟩ :=
    exists_nativeWeilPeterssonFiniteCompactKernel R hp hg hgenus hΓ hfree hsmooth
  obtain ⟨r, hr, hanalytic⟩ := finiteHarmonicKernelIntegral_analytic a φ ha F hF hFD.1
  let K : E × E → ℂ := fun Q =>
    let W := normalizedSolution (finiteHarmonicComplexCoefficient a Q)
    (12 / Real.pi : ℂ) * ∫ s in F, conj (a k s) * ∫ τ in upperHalf,
      a j τ * (dz W τ * dz W (conj s) / (W τ - W (conj s)) ^ 2) ^ 2
  have hK : ContDiffAt ℝ ∞ K (0 : E × E) :=
    ((hanalytic j k).2 0 (mem_ball_self hr)).restrictScalars.contDiffAt
  let diagonal : E → E × E := fun t => (t, fun i => conj (t i))
  have hconj : ContDiffAt ℝ ∞ (fun t : E => fun i => conj (t i)) 0 := by
    apply contDiffAt_pi.mpr
    intro i
    exact Complex.conjCLE.contDiff.comp_contDiffAt 0
      (contDiffAt_pi.mp (contDiffAt_id : ContDiffAt ℝ ∞ (fun t : E => t) 0) i)
  have hdiagonal : ContDiffAt ℝ ∞ diagonal (0 : E) := contDiffAt_id.prodMk hconj
  have hzero : diagonal 0 = 0 := by
    change ((0 : E), fun _ : I => conj (0 : ℂ)) = ((0 : E), (0 : E))
    apply Prod.ext
    · rfl
    · funext i
      exact map_zero (starRingEnd ℂ)
  have hK' : ContDiffAt ℝ ∞ K (diagonal 0) := by rw [hzero]; exact hK
  have hKD : ContDiffAt ℝ ∞ (fun t => K (diagonal t)) (0 : E) :=
    hK'.comp 0 hdiagonal
  have hopen : IsOpen {t : E | ‖(L).symm t‖ < 1 / 2} :=
    isOpen_lt (L).symm.continuous.norm continuous_const
  have hmem : (0 : E) ∈ {t : E | ‖(L).symm t‖ < 1 / 2} := by
    have hLzero : (L).symm (0 : E) = (0 : BersWeighted.Automorphic Γ) :=
      map_zero (L).symm
    change ‖(L).symm (0 : E)‖ < (1 / 2 : ℝ)
    rw [hLzero, norm_zero]
    norm_num
  apply hKD.congr_of_eventuallyEq
  filter_upwards [hopen.mem_nhds hmem] with t ht
  exact hkernel t ht j k

/-- The original integral-defined native WP form is real C∞ in every actual
canonical Bers chart. Only the original smoothing premise is retained. -/
theorem nativeWeilPeterssonLocalCoefficientSmoothness :
    Unproved.Teichmuller.WeilPeterssonLocalCoefficientSmoothness
      R hp hg hgenus hΓ hfree hsmooth := by
  classical
  intro a j k
  change ContDiffOn ℝ ∞ (coeff (basePoint R) j k) U
  apply (chart (basePoint R)).open_target.contDiffOn_iff.mpr
  intro t ht
  have htrange := ht
  rw [nativeWeilPeterssonCoordinateChart_target_eq_range] at htrange
  obtain ⟨b, hb⟩ := htrange
  obtain ⟨ν, hν⟩ := coefficientProjectionBall_surjective R hg hgenus hΓ hfree hp b
  have hpoint : β ν.val = b :=
    (coefficientProjection_ball R hg hgenus hΓ hfree hp ν).trans hν
  let Y := deformedNativeSurface R hgenus hΓ hp ν
  let hpY := deformedNativeSurface_uniformization R hgenus hΓ hp ν
  let hY := deformedNativeSurface_hasGenus R hgenus hΓ hp ν
  let hΔ := (deformedGroup_spec hΓ ν).1
  let hfY := deformedNativeSurface_actsFreely R hgenus hΓ hp ν
  let coeffY := nativeWeilPeterssonLocalCoefficient Y hpY hg hY hΔ hfY hsmooth (basePoint Y)
  let f := deformedReferenceWeilPeterssonCoordinateMap R hp hg hgenus hΓ ν
  have hcenter : f t = 0 := by
    rw [← hb, ← hpoint]
    exact deformedReferenceWeilPeterssonCoordinateMap_center
      R hp hg hgenus hΓ hfree ν
  have hf : ContDiffAt ℝ ∞ f t :=
    ((deformedReferenceWeilPeterssonCoordinateMap_analytic
      R hp hg hgenus hΓ hfree hsmooth ν).1 t ht).restrictScalars.contDiffAt
  have hdf : ContDiffAt ℝ ∞ (fderiv ℝ f) t := hf.fderiv_right (by simp)
  have hentry (c d : I) :
      ContDiffAt ℝ ∞ (fun x => (fderiv ℝ f x (Pi.single c 1)) d) t := by
    have hv : ContDiffAt ℝ ∞ (fun x => fderiv ℝ f x (Pi.single c 1)) t :=
      hdf.clm_apply contDiffAt_const
    exact contDiffAt_pi.mp hv d
  have hc (c d : I) : ContDiffAt ℝ ∞ (fun x => coeffY c d (f x)) t := by
    have h0 : ContDiffAt ℝ ∞ (coeffY c d) (f t) := by
      rw [hcenter]
      exact nativeWeilPeterssonLocalCoefficient_contDiffAt_zero Y hpY hg hY hΔ hfY hsmooth c d
    exact h0.comp t hf
  have hsum : ContDiffAt ℝ ∞
      (fun x => ∑ c, ∑ d, (fderiv ℝ f x (Pi.single j 1)) c *
        conj ((fderiv ℝ f x (Pi.single k 1)) d) * coeffY c d (f x)) t := by
    exact ContDiffAt.sum fun c _ => ContDiffAt.sum fun d _ =>
      ((hentry j c).mul (Complex.conjCLE.contDiff.comp_contDiffAt t (hentry k d))).mul (hc c d)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [(chart (basePoint R)).open_target.mem_nhds ht] with x hx
  simpa [Pi.single_apply] using
    reference_hermitian_pullback R hp hg hgenus hΓ hfree hsmooth ν x hx
      (Pi.single j 1) (Pi.single k 1)

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
