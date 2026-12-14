module

public import LowDimensionalTopology.Geometry.Teichmuller.FrickeBoundaryMatrixRecovery
public import LowDimensionalTopology.Geometry.Teichmuller.FiniteHarmonicBoundaryAnalytic

/-!
# The unchanged Fricke vector in the actual finite harmonic family

The positive-c generators give two fixed finite boundary inputs. Their
actual normalized-solution values determine the original ordered matrix
entries, so the original finite Fricke vector is real analytic at the
origin of the genuine harmonic coefficient family.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped UpperHalfPlane ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation LiZhongQC
open GammaMeasurableBeltrami NormalizedCoefficientTransport TeichmullerSpace

/-- Distinct finite inputs of a matrix with nonzero lower-left entry give
the exact nonzero differences in the original boundary recovery formula. -/
theorem bookCoordinatesFromBoundary_nondegenerate (M : RealSL) (hc : M 1 0 ≠ 0)
    (u v : ℝ) (huv : u ≠ v)
    (hu : M 1 0 * u + M 1 1 ≠ 0) (hv : M 1 0 * v + M 1 1 ≠ 0) :
    let A := M 0 0 / M 1 0
    let B := (M 0 0 * u + M 0 1) / (M 1 0 * u + M 1 1)
    let C := (M 0 0 * v + M 0 1) / (M 1 0 * v + M 1 1)
    A - B ≠ 0 ∧ A - C ≠ 0 ∧ C - B ≠ 0 := by
  let a := M 0 0
  let b := M 0 1
  let c := M 1 0
  let d := M 1 1
  have hdet : a * d - b * c = 1 := hnf_sl2_det M
  have hA (x : ℝ) (hx : c * x + d ≠ 0) :
      a / c - (a * x + b) / (c * x + d) = 1 / (c * (c * x + d)) := by
    rw [div_sub_div a (a * x + b) hc hx]
    congr 1
    linear_combination hdet
  have hCB : (a * v + b) / (c * v + d) - (a * u + b) / (c * u + d) =
      (v - u) / ((c * v + d) * (c * u + d)) := by
    rw [div_sub_div (a * v + b) (a * u + b) hv hu]
    congr 1
    linear_combination (v - u) * hdet
  change a / c - (a * u + b) / (c * u + d) ≠ 0 ∧
    a / c - (a * v + b) / (c * v + d) ≠ 0 ∧
    (a * v + b) / (c * v + d) - (a * u + b) / (c * u + d) ≠ 0
  rw [hA u hu, hA v hv, hCB]
  exact ⟨one_div_ne_zero (mul_ne_zero hc hu), one_div_ne_zero (mul_ne_zero hc hv),
    div_ne_zero (sub_ne_zero.mpr huv.symm) (mul_ne_zero hv hu)⟩

/-- The original finite ordering is recovered from its two triples per
handle, with every one of the six coordinates retained. -/
theorem contDiffAt_of_ambientFirstBookTriple
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℕ} {F : E → Fin (6 * g - 6) → ℝ} {x : E}
    (h : ∀ (i : Fin (g - 1)) (b : Fin 2),
      ContDiffAt ℝ ω (fun t => ambientFirstBookTriple (F t) i b) x) :
    ContDiffAt ℝ ω F x := by
  apply contDiffAt_pi.mpr
  intro j
  obtain ⟨⟨i, k⟩, rfl⟩ := (bookIndexEquiv g).surjective j
  have h0 := h i 0
  have h1 := h i 1
  fin_cases k
  · simpa [ambientFirstBookTriple] using h0.fst
  · simpa [ambientFirstBookTriple] using h0.snd.fst
  · simpa [ambientFirstBookTriple] using h0.snd.snd
  · simpa [ambientFirstBookTriple] using h1.fst
  · simpa [ambientFirstBookTriple] using h1.snd.fst
  · simpa [ambientFirstBookTriple] using h1.snd.snd

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    (P : NormalizedCanonicalFuchsianModel hg e (MarkedRiemannSurface.refl R))
    {Γ : Subgroup Deck} (hΓ : IsFuchsian Γ) (hfree : ActsFreely Γ)
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      IsUniformization (S := X) Γ (P.model.halfPlaneCover : ℍ → X))

/-- Real analyticity at zero concerns the original `hA` coordinate map
evaluated on the actual harmonic coefficient projection. -/
theorem finiteFrickeCoordinates_harmonic_contDiffAt_zero
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e) :
    ContDiffAt ℝ ω (fun t : Fin (3 * g - 3) → ℂ =>
      finiteFrickeCoordinates hA
        (coefficientProjection R hg hgenus (canonicalHandleGroupPresentation g) hΓ hfree hp
          (BersWeighted.ahlforsWeill
            ((weightedLinearBersCoordinates R hg hgenus
              (canonicalHandleGroupPresentation g) hΓ hp).symm t)))) 0 := by
  let L := weightedLinearBersCoordinates R hg hgenus
    (canonicalHandleGroupPresentation g) hΓ hp
  let f := nativeFiniteHarmonicBoundaryValue R hp hg hgenus hΓ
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
    nativeFiniteHarmonicBoundaryValue_contDiffAt_zero R hp hg hgenus hΓ x
  have hz (x : ℝ) : f 0 x = x := nativeFiniteHarmonicBoundaryValue_zero R hp hg hgenus hΓ x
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
  let ν := nativeWeilPeterssonHarmonicParameter R hp hg hgenus hΓ t ht
  have hproj : coefficientProjection R hg hgenus (canonicalHandleGroupPresentation g)
      hΓ hfree hp (BersWeighted.ahlforsWeill (L.symm t)) =
      coefficientProjectionBall R hg hgenus (canonicalHandleGroupPresentation g)
        hΓ hfree hp ν := coefficientProjection_ball R hg hgenus hΓ hfree hp ν
  change ambientFirstBookTriple (finiteFrickeCoordinates hA
    (coefficientProjection R hg hgenus (canonicalHandleGroupPresentation g)
      hΓ hfree hp (BersWeighted.ahlforsWeill (L.symm t)))) i b = _
  rw [hproj, finiteFrickeCoordinates_coefficient_boundary R hg hgenus P hΓ hfree hp
    hA ν i b u v huv hu hv]
  dsimp only
  simp only [f, nativeFiniteHarmonicBoundaryValue_eq_normalizedMap R hp hg hgenus hΓ t ht]
  rfl

end LowDimensionalTopology.Geometry.Teichmuller
