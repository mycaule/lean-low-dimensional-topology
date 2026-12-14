/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCuffAnalyticParameter
public import LowDimensionalTopology.Geometry.Teichmuller.HyperbolicCommonFootParameter

/-!
# One analytic parameter frame for all fixed original words

The same ordered canonical generator germs evaluate every fixed source word
and one expanding cuff frame normalizes all of them simultaneously.  Every
conjugated entry is analytic and retains the same actual canonical word up
to a nonzero raw scalar.  In particular, the two neighboring cuff words can
be evaluated in this frame without introducing independent eigenframes or
parameter-dependent representative signs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped UpperHalfPlane Topology

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g}

/-- All original fixed words have genuine analytic entry germs in the
same constructed positive cuff normalizer.  The normalizer is built from
the prescribed main word; every other word retains its literal ordered
canonical matrix evaluation at every nearby actual model. -/
theorem exists_canonicalLocal_analytic_all_word_parameters
    {m : MarkedRiemannSurface.{0, 0} R}
    (P : NormalizedCanonicalFuchsianModel hg e m)
    (hP : Unproved.Teichmuller.CanonicalLastPairAxisAlternation P)
    (w : FreeGroup (StandardLabels g))
    (ht : 4 < (Matrix.trace
      (FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) w).val) ^ 2) :
    ∃ (ε : ℝ)
      (W : (Fin (6 * g - 6) → ℝ) → FreeGroup (StandardLabels g) → FrickeRawWordMatrix)
      (E : (Fin (6 * g - 6) → ℝ) → Matrix.SpecialLinearGroup (Fin 2) ℝ),
      (ε = 1 ∨ ε = -1) ∧
      (∀ u i j, AnalyticAt ℝ (fun x => W x u i j)
        (flattenFirstBookData P.firstBookCoordinates)) ∧
      (∀ i j, AnalyticAt ℝ (fun x => E x i j)
        (flattenFirstBookData P.firstBookCoordinates)) ∧
      (∀ u i j, AnalyticAt ℝ
        (fun x => ((E x)⁻¹.val * W x u * (E x).val) i j)
        (flattenFirstBookData P.firstBookCoordinates)) ∧
      AnalyticAt ℝ (fun x => rawHyperbolicLogPeriod (ε • W x w))
        (flattenFirstBookData P.firstBookCoordinates) ∧
      ∀ᶠ x in 𝓝 (flattenFirstBookData P.firstBookCoordinates),
        0 < rawHyperbolicEigenMinus (ε • W x w) ∧
        rawHyperbolicEigenMinus (ε • W x w) < rawHyperbolicEigenPlus (ε • W x w) ∧
        (E x)⁻¹.val * (ε • W x w) * (E x).val =
          !![rawHyperbolicEigenPlus (ε • W x w), 0; 0, rawHyperbolicEigenMinus (ε • W x w)] ∧
        ∀ (n : MarkedRiemannSurface.{0, 0} R) (Q : NormalizedCanonicalFuchsianModel hg e n),
          Unproved.Teichmuller.CanonicalLastPairAxisAlternation Q →
          flattenFirstBookData Q.firstBookCoordinates = x →
          ∀ u : FreeGroup (StandardLabels g),
          ∃ q : ℝ, q ≠ 0 ∧ W x u = q •
            (FreeGroup.lift (fun s => Q.matrices ((edgeLabelEquiv g).symm s)) u).val := by
  obtain ⟨B, hB, hnear⟩ := exists_canonicalLocalRawGenerators P hP
  let v := flattenFirstBookData P.firstBookCoordinates
  let W : (Fin (6 * g - 6) → ℝ) → FreeGroup (StandardLabels g) → FrickeRawWordMatrix :=
    fun x u => frickeRawWordEval u (fun s => B x ((edgeLabelEquiv g).symm s))
  have hW : ∀ u i j, AnalyticAt ℝ (fun x => W x u i j) v := by
    intro u
    exact frickeRawWordEval_entry_analyticAt u _ v (fun s i j => hB _ i j)
  have hmatch : ∀ᶠ x in 𝓝 v,
      ∀ (n : MarkedRiemannSurface.{0, 0} R) (Q : NormalizedCanonicalFuchsianModel hg e n),
        Unproved.Teichmuller.CanonicalLastPairAxisAlternation Q →
        flattenFirstBookData Q.firstBookCoordinates = x →
        ∀ u : FreeGroup (StandardLabels g),
        ∃ q : ℝ, q ≠ 0 ∧ W x u = q •
          (FreeGroup.lift (fun s => Q.matrices ((edgeLabelEquiv g).symm s)) u).val := by
    filter_upwards [hnear] with x hx n Q hQ hcoord u
    have hs := hx n Q hQ hcoord
    choose c hc hBc using hs
    exact frickeRawWordEval_eq_smul_lift u _
      (fun s => Q.matrices ((edgeLabelEquiv g).symm s))
      (fun s => c ((edgeLabelEquiv g).symm s))
      (fun s => hc ((edgeLabelEquiv g).symm s))
      (fun s => hBc ((edgeLabelEquiv g).symm s))
  obtain ⟨q₀, hq₀, hW₀⟩ := hmatch.self_of_nhds m P hP rfl w
  have hspec : 0 < (W v w).det ∧ 0 < rawHyperbolicDiscriminant (W v w) := by
    rw [hW₀]
    exact rawHyperbolic_smul_SL_spec _ q₀ hq₀ ht
  obtain ⟨ε, E, hε, hE, hframe⟩ :=
    rawHyperbolic_exists_local_analytic_SL_parameter_frame (hW w) hspec.1 hspec.2
  have hεW : ∀ i j, AnalyticAt ℝ (fun x => (ε • W x w) i j) v := by
    intro i j
    exact analyticAt_const.mul (hW w i j)
  have hdisc : 0 < rawHyperbolicDiscriminant (ε • W v w) := by
    rw [rawHyperbolicDiscriminant_smul]
    rcases hε with rfl | rfl <;> simpa only [one_pow, neg_one_sq, one_mul] using hspec.2
  obtain ⟨hplus, hminus⟩ := rawHyperbolicEigenvalues_analyticAt hεW hdisc
  have hbase := hframe.self_of_nhds
  have hratio := hplus.div hminus hbase.1.ne'
  have hlogReal : AnalyticAt ℝ Real.log
      (rawHyperbolicEigenPlus (ε • W v w) / rawHyperbolicEigenMinus (ε • W v w)) :=
    analyticAt_log (div_pos (hbase.1.trans hbase.2.1) hbase.1)
  have hlog : AnalyticAt ℝ (fun x => rawHyperbolicLogPeriod (ε • W x w)) v :=
    hlogReal.comp (f := fun x : Fin (6 * g - 6) → ℝ =>
      rawHyperbolicEigenPlus (ε • W x w) / rawHyperbolicEigenMinus (ε • W x w)) hratio
  refine ⟨ε, W, E, hε, hW, hE, ?_, hlog, ?_⟩
  · intro u
    exact analyticAt_SL_parameter_conjugation_entries (hW u) hE
  · filter_upwards [hframe, hmatch] with x hx hmatchx
    exact ⟨hx.1, hx.2.1, hx.2.2, hmatchx⟩

/-- Normalized raw entries retain the SAME actual word in the SAME frame,
with exactly its original nonzero scalar. -/
theorem raw_word_parameter_conjugation_eq_smul
    (E S : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (W : FrickeRawWordMatrix) (q : ℝ) (hW : W = q • S.val) :
    E⁻¹.val * W * E.val = q • (E⁻¹ * S * E).val := by
  simp only [hW, Matrix.mul_smul, Matrix.smul_mul, Matrix.SpecialLinearGroup.coe_mul]

end LowDimensionalTopology.Geometry.Teichmuller
