/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.HyperbolicAnalyticParameterAction
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCuffFixedWord
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalLocalRawGenerators
public import LowDimensionalTopology.Geometry.Teichmuller.FrickeGeodesicLengthWordCovers

/-!
# Analytic parameters for the same full original cuff word

For a fixed source word, the existing ordered Fricke generators provide
one genuine raw analytic matrix family at each actual parameter.  Its
constructed determinant-one frame and logarithmic eigenvalue ratio work
for every nearby actual canonical model.  When the fixed word is chosen
from an original cuff, the ratio is its entire original BV period in
every compatible original realization.

This construction does not assert that the other two fixed words of a
seam project to the selected shortest seams.  That additional geometric
identification is still needed for the original whole-image phase theorem.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped UpperHalfPlane Topology

namespace LowDimensionalTopology.Geometry.Teichmuller

open Hyperbolic Mobius Surfaces Surfaces.HandlePresentation

/-- The oriented positive logarithmic period of a positive hyperbolic
raw representative.  Its value is independent of the common scale of the
two positive eigenvalues. -/
def rawHyperbolicLogPeriod (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.log (rawHyperbolicEigenPlus A / rawHyperbolicEigenMinus A)

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g}

/-- The actual canonical Fricke matrices supply analytic normalizing
parameters for the SAME fixed word, at every nearby actual model. -/
theorem exists_canonicalLocal_analytic_word_parameter
    {m : MarkedRiemannSurface.{0, 0} R}
    (P : NormalizedCanonicalFuchsianModel hg e m)
    (hP : Unproved.Teichmuller.CanonicalLastPairAxisAlternation P)
    (w : FreeGroup (StandardLabels g))
    (ht : 4 < (Matrix.trace
      (FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) w).val) ^ 2) :
    ∃ (ε : ℝ)
      (W : (Fin (6 * g - 6) → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (E : (Fin (6 * g - 6) → ℝ) → Matrix.SpecialLinearGroup (Fin 2) ℝ),
      (ε = 1 ∨ ε = -1) ∧
      (∀ i j, AnalyticAt ℝ (fun x => W x i j) (flattenFirstBookData P.firstBookCoordinates)) ∧
      (∀ i j, AnalyticAt ℝ (fun x => E x i j) (flattenFirstBookData P.firstBookCoordinates)) ∧
      AnalyticAt ℝ (fun x => rawHyperbolicLogPeriod (ε • W x))
        (flattenFirstBookData P.firstBookCoordinates) ∧
      ∀ᶠ x in 𝓝 (flattenFirstBookData P.firstBookCoordinates),
        0 < rawHyperbolicEigenMinus (ε • W x) ∧
        rawHyperbolicEigenMinus (ε • W x) < rawHyperbolicEigenPlus (ε • W x) ∧
        (E x)⁻¹.val * (ε • W x) * (E x).val =
          !![rawHyperbolicEigenPlus (ε • W x), 0; 0, rawHyperbolicEigenMinus (ε • W x)] ∧
        ∀ (n : MarkedRiemannSurface.{0, 0} R) (Q : NormalizedCanonicalFuchsianModel hg e n),
          Unproved.Teichmuller.CanonicalLastPairAxisAlternation Q →
          flattenFirstBookData Q.firstBookCoordinates = x →
          ∃ q : ℝ, q ≠ 0 ∧ W x = q •
            (FreeGroup.lift (fun s => Q.matrices ((edgeLabelEquiv g).symm s)) w).val := by
  obtain ⟨B, hB, hnear⟩ := exists_canonicalLocalRawGenerators P hP
  let v := flattenFirstBookData P.firstBookCoordinates
  let W : (Fin (6 * g - 6) → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun x =>
    frickeRawWordEval w (fun s => B x ((edgeLabelEquiv g).symm s))
  have hW : ∀ i j, AnalyticAt ℝ (fun x => W x i j) v :=
    frickeRawWordEval_entry_analyticAt w _ v (fun s i j => hB _ i j)
  have hmatch : ∀ᶠ x in 𝓝 v,
      ∀ (n : MarkedRiemannSurface.{0, 0} R) (Q : NormalizedCanonicalFuchsianModel hg e n),
        Unproved.Teichmuller.CanonicalLastPairAxisAlternation Q →
        flattenFirstBookData Q.firstBookCoordinates = x →
        ∃ q : ℝ, q ≠ 0 ∧ W x = q •
          (FreeGroup.lift (fun s => Q.matrices ((edgeLabelEquiv g).symm s)) w).val := by
    filter_upwards [hnear] with x hx n Q hQ hcoord
    have hs := hx n Q hQ hcoord
    choose c hc hBc using hs
    exact frickeRawWordEval_eq_smul_lift w _
      (fun s => Q.matrices ((edgeLabelEquiv g).symm s))
      (fun s => c ((edgeLabelEquiv g).symm s))
      (fun s => hc ((edgeLabelEquiv g).symm s))
      (fun s => hBc ((edgeLabelEquiv g).symm s))
  obtain ⟨q₀, hq₀, hW₀⟩ := hmatch.self_of_nhds m P hP rfl
  have hspec : 0 < (W v).det ∧ 0 < rawHyperbolicDiscriminant (W v) := by
    rw [hW₀]
    exact rawHyperbolic_smul_SL_spec _ q₀ hq₀ ht
  obtain ⟨ε, E, hε, hE, hframe⟩ :=
    rawHyperbolic_exists_local_analytic_SL_parameter_frame hW hspec.1 hspec.2
  have hεW : ∀ i j, AnalyticAt ℝ (fun x => (ε • W x) i j) v := by
    intro i j
    exact analyticAt_const.mul (hW i j)
  have hdisc : 0 < rawHyperbolicDiscriminant (ε • W v) := by
    rw [rawHyperbolicDiscriminant_smul]
    rcases hε with rfl | rfl <;> simpa only [one_pow, neg_one_sq, one_mul] using hspec.2
  obtain ⟨hplus, hminus⟩ := rawHyperbolicEigenvalues_analyticAt hεW hdisc
  have hbase := hframe.self_of_nhds
  have hratio := hplus.div hminus hbase.1.ne'
  have hlogReal : AnalyticAt ℝ Real.log
      (rawHyperbolicEigenPlus (ε • W v) / rawHyperbolicEigenMinus (ε • W v)) :=
    analyticAt_log (div_pos (hbase.1.trans hbase.2.1) hbase.1)
  have hlog : AnalyticAt ℝ (fun x => rawHyperbolicLogPeriod (ε • W x)) v :=
    hlogReal.comp (f := fun x : Fin (6 * g - 6) → ℝ =>
      rawHyperbolicEigenPlus (ε • W x) / rawHyperbolicEigenMinus (ε • W x)) hratio
  refine ⟨ε, W, E, hε, hW, hE, hlog, ?_⟩
  filter_upwards [hframe, hmatch] with x hx hmatchx
  exact ⟨hx.1, hx.2.1, hx.2.2, hmatchx⟩

/-- One fixed source word has genuine analytic parameter frames whose
actual native period is the ENTIRE original cuff period in every nearby
compatible realization.  Realization existence is not assumed or asserted.
No phase, foot, clock or period certificate is an input. -/
theorem OriginalFNRealization.exists_analytic_full_cuff_word_parameter
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc) (hgenus : R.HasGenus g)
    (j : Fin (3 * g - 3)) :
    ∃ w : FreeGroup (StandardLabels g),
      ∀ (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m)
        (_hP : Unproved.Teichmuller.CanonicalLastPairAxisAlternation P),
      ∃ (ε : ℝ)
        (W : (Fin (6 * g - 6) → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
        (E : (Fin (6 * g - 6) → ℝ) → Matrix.SpecialLinearGroup (Fin 2) ℝ),
        (ε = 1 ∨ ε = -1) ∧
        (∀ i k, AnalyticAt ℝ (fun x => W x i k) (flattenFirstBookData P.firstBookCoordinates)) ∧
        (∀ i k, AnalyticAt ℝ (fun x => E x i k) (flattenFirstBookData P.firstBookCoordinates)) ∧
        AnalyticAt ℝ (fun x => rawHyperbolicLogPeriod (ε • W x))
          (flattenFirstBookData P.firstBookCoordinates) ∧
        ∀ᶠ x in 𝓝 (flattenFirstBookData P.firstBookCoordinates),
          ∀ (n : MarkedRiemannSurface.{0, 0} R) (Q : NormalizedCanonicalFuchsianModel hg e n),
            Unproved.Teichmuller.CanonicalLastPairAxisAlternation Q →
            flattenFirstBookData Q.firstBookCoordinates = x →
            ∀ (D : OriginalFNRealization Q.model inc) (_t : OriginalFNMarkedTransport D₀ n D),
            let S := FreeGroup.lift (fun s => Q.matrices ((edgeLabelEquiv g).symm s)) w
            LiZhongQC.Covers Q.model.halfPlaneCover S (D.cuff j).toLoop ∧
            rawHyperbolicLogPeriod (ε • W x) = (D.cuff j).length.toReal ∧
            ∀ t : ℝ,
              normalizerGeodesic (Matrix.SpecialLinearGroup.mapGL ℝ (E x)⁻¹)
                (t + (D.cuff j).length.toReal) =
              S • normalizerGeodesic (Matrix.SpecialLinearGroup.mapGL ℝ (E x)⁻¹) t := by
  let := R.compactSpace
  obtain ⟨β, w, _hβ, hw⟩ :=
    fixedSourceLoop_word_covers_freeClass R hg e (D₀.cuff j).toLoop
  have htrace (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m) :
      4 < (Matrix.trace
        (FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) w).val) ^ 2 := by
    obtain ⟨hcov, hfree⟩ := hw m P
    exact traceSquare_gt_four_of_essential_word_covers R hg hgenus
      (D₀.cuff j).toLoop (D₀.cuff j).not_isNullHomotopicLoop m P.model _ hfree _
      (canonicalWord_preserves_halfPlaneCover P w) hcov
  refine ⟨w, ?_⟩
  intro m P hP
  obtain ⟨ε, W, E, hε, hW, hE, hL, hnear⟩ :=
    exists_canonicalLocal_analytic_word_parameter P hP w (htrace m P)
  refine ⟨ε, W, E, hε, hW, hE, hL, ?_⟩
  filter_upwards [hnear] with x hx n Q hQ hcoord D t
  let := n.surface.toRiemannAtlas.toChartedSpace
  let S := FreeGroup.lift (fun s => Q.matrices ((edgeLabelEquiv g).symm s)) w
  obtain ⟨Γ, hΓ, hp⟩ := Q.model.exists_halfPlaneCover_uniformization
  have hSΓ : S ∈ Γ := (hΓ S).mpr (canonicalWord_preserves_halfPlaneCover Q w)
  obtain ⟨hcov, hfree⟩ := hw n Q
  have hDcov : LiZhongQC.Covers Q.model.halfPlaneCover S (D.cuff j).toLoop :=
    covers_of_oriented_free_homotopy hp S hSΓ hcov
      (LiZhongQC.s30b_fh_trans (LiZhongQC.s30b_fh_symm hfree) (t.cuff_orientation j))
  obtain ⟨q, hq, hraw⟩ := hx.2.2.2 n Q hQ hcoord
  have hεq : ε * q ≠ 0 := mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num) hq
  have hεraw : ε • W x = (ε * q) • S.val := by rw [hraw, smul_smul]
  have hnontrivial : realSLMobius S ≠ 1 := by
    intro hzero
    have hid : realSLMobius S = realSLMobius (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) := by
      simpa only [map_one] using hzero
    have htS := htrace n Q
    change 4 < (Matrix.trace S.val) ^ 2 at htS
    rcases (realSLMobius_eq_iff_sign S 1).mp hid with h | h
    · rw [← h] at htS
      norm_num [Matrix.trace_fin_two] at htS
    · have hneg : -1 = S := by simpa only [neg_neg] using congrArg Neg.neg h
      rw [← hneg] at htS
      norm_num [Matrix.trace_fin_two] at htS
  obtain ⟨hlength, hperiod⟩ := (D.cuff j).full_period_of_raw_parameter_frame
    hp S (E x) hSΓ hnontrivial (htrace n Q) hDcov (ε • W x) (ε * q)
    (rawHyperbolicEigenPlus (ε • W x)) (rawHyperbolicEigenMinus (ε • W x))
    hεq hεraw hx.1 hx.2.1 hx.2.2.1
  exact ⟨hDcov, hlength, hperiod⟩

end LowDimensionalTopology.Geometry.Teichmuller
