module

public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.Products.IntersectingHyperbolicProducts
public import LowDimensionalTopology.Geometry.Hyperbolic.Isometry.PositiveTranslationLength
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.HyperbolicReflectionPencils
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicLength

/-!
# Length lower bounds for actual intersecting covering words

For two actual hyperbolic matrices whose axes meet, the translation length of
their product is at least the difference of their translation lengths. The
same estimate retains every positive power of the first matrix. Applying the
full-period covering formula gives an inequality for the original geodesic
lengths, without replacing a covering matrix by a primitive generator.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Hyperbolic

private theorem projection_ne_one_of_trace_sq_gt_four
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (ht : 4 < (Matrix.trace A.val) ^ 2) : realSLMobius A ≠ 1 := by
  intro h
  have he := hSL_trace_sq_of_projection_one A h
  linarith

/-- Intersecting actual axes give the reverse triangle inequality for the
translation length of their actual product. -/
theorem hTranslationLength_abs_sub_le_product_of_axes_meet
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : realSLMobius A ≠ 1) (hB : realSLMobius B ≠ 1)
    (htA : 4 < (Matrix.trace A.val) ^ 2) (htB : 4 < (Matrix.trace B.val) ^ 2)
    (htAB : 4 < (Matrix.trace (A * B).val) ^ 2)
    (p : ℍ) (hpA : p ∈ (hHyperbolicAxis A hA htA).carrier)
    (hpB : p ∈ (hHyperbolicAxis B hB htB).carrier) :
    |hTranslationLength (hSLIsometry A) - hTranslationLength (hSLIsometry B)| ≤
      hTranslationLength (hSLIsometry (A * B)) := by
  obtain ⟨w, ⟨_hw, hAw, hTA⟩, _⟩ :=
    realSL_hyperbolic_halfturn_factor A hA htA p hpA
  obtain ⟨u, ⟨_hu, hBu, hTB⟩, _⟩ :=
    realSL_hyperbolic_halfturn_factor B hB htB p hpB
  have hpw : p ≠ w := by
    intro he
    have hpos := hHyperbolic_translationLength_pos A hA htA
    rw [he, dist_self, mul_zero] at hTA
    linarith
  have hpu : p ≠ u := by
    intro he
    have hpos := hHyperbolic_translationLength_pos B hB htB
    rw [he, dist_self, mul_zero] at hTB
    linarith
  let θ := hInteriorAngleMeasure (hRayThrough p w hpw) (hRayThrough p u hpu)
  let E := Real.cosh (dist p w) * Real.cosh (dist p u) +
    Real.sinh (dist p w) * Real.sinh (dist p u) * Real.cos θ
  have hcomp : Real.cosh (dist p w - dist p u) ≤ E := by
    rw [Real.cosh_sub]
    have hs : 0 ≤ Real.sinh (dist p w) * Real.sinh (dist p u) :=
      mul_nonneg (Real.sinh_nonneg_iff.mpr dist_nonneg)
        (Real.sinh_nonneg_iff.mpr dist_nonneg)
    have hc := Real.neg_one_le_cos θ
    dsimp only [E]
    nlinarith [mul_nonneg hs (show 0 ≤ Real.cos θ + 1 by linarith)]
  have hE : 0 ≤ E := (Real.cosh_pos _).le.trans hcomp
  have htrace := hHyperbolic_product_trace_of_halfTurn_factors A B p w u hAw hBu hpw hpu
  change |Matrix.trace (A * B).val| / 2 = |E| at htrace
  rw [abs_of_nonneg hE] at htrace
  have hAB := projection_ne_one_of_trace_sq_gt_four (A * B) htAB
  rw [hHyperbolic_translation_abs_trace (A * B) hAB htAB] at htrace
  have ha : dist p w = hTranslationLength (hSLIsometry A) / 2 := by linarith
  have hb : dist p u = hTranslationLength (hSLIsometry B) / 2 := by linarith
  rw [ha, hb, ← htrace] at hcomp
  have habs := Real.cosh_le_cosh.mp hcomp
  rw [abs_of_pos (half_pos (hHyperbolic_translationLength_pos (A * B) hAB htAB))] at habs
  have hdiv : hTranslationLength (hSLIsometry A) / 2 -
      hTranslationLength (hSLIsometry B) / 2 =
      (hTranslationLength (hSLIsometry A) - hTranslationLength (hSLIsometry B)) / 2 := by ring
  rw [hdiv, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs
  linarith

/-- Every positive power has the same actual hyperbolic axis. -/
theorem hHyperbolicAxis_pow_eq
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : realSLMobius A ≠ 1) (htA : 4 < (Matrix.trace A.val) ^ 2)
    {n : ℕ} (_hn : 0 < n)
    (hAn : realSLMobius (A ^ n) ≠ 1)
    (htAn : 4 < (Matrix.trace (A ^ n).val) ^ 2) :
    hHyperbolicAxis (A ^ n) hAn htAn = hHyperbolicAxis A hA htA := by
  have hinv (k : ℕ) : (A ^ k • · : ℍ → ℍ) '' (hHyperbolicAxis A hA htA).carrier =
      (hHyperbolicAxis A hA htA).carrier := by
    induction k with
    | zero => simp only [pow_zero, one_smul, image_id']
    | succ k hk =>
      calc
        _ = (A ^ k • · : ℍ → ℍ) ''
            ((A • · : ℍ → ℍ) '' (hHyperbolicAxis A hA htA).carrier) := by
          rw [image_image]
          simp only [pow_succ, mul_smul]
        _ = _ := by rw [hHyperbolicAxis_invariant A hA htA, hk]
  exact (hHyperbolicAxis_unique_invariant (A ^ n) hAn htAn
    (hHyperbolicAxis A hA htA) (hinv n)).symm

/-- The actual product with a positive power controls that power's entire
translation length whenever the original two axes meet. -/
theorem hTranslationLength_pow_le_sum_of_axes_meet
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hA : realSLMobius A ≠ 1) (hB : realSLMobius B ≠ 1)
    (htA : 4 < (Matrix.trace A.val) ^ 2) (htB : 4 < (Matrix.trace B.val) ^ 2)
    {n : ℕ} (hn : 0 < n)
    (htAB : 4 < (Matrix.trace (A ^ n * B).val) ^ 2)
    (p : ℍ) (hpA : p ∈ (hHyperbolicAxis A hA htA).carrier)
    (hpB : p ∈ (hHyperbolicAxis B hB htB).carrier) :
    (n : ℝ) * hTranslationLength (hSLIsometry A) ≤
      hTranslationLength (hSLIsometry B) + hTranslationLength (hSLIsometry (A ^ n * B)) := by
  have hh : 2 < |Matrix.trace (A ^ n).val| := by
    simpa only [LiZhongQC.IsHyperbolic, LiZhongQC.slTrace, Matrix.trace_fin_two] using
      qc_isHyperbolic_pow A hA htA hn
  have htAn : 4 < (Matrix.trace (A ^ n).val) ^ 2 := by
    nlinarith [sq_abs (Matrix.trace (A ^ n).val)]
  have hAn := projection_ne_one_of_trace_sq_gt_four (A ^ n) htAn
  have hpAn : p ∈ (hHyperbolicAxis (A ^ n) hAn htAn).carrier := by
    rw [hHyperbolicAxis_pow_eq A hA htA hn hAn htAn]
    exact hpA
  have h := hTranslationLength_abs_sub_le_product_of_axes_meet
    (A ^ n) B hAn hB htAn htB htAB p hpAn hpB
  rw [hSL_translationLength_pow A hA htA] at h
  linarith [le_abs_self ((n : ℝ) * hTranslationLength (hSLIsometry A) -
    hTranslationLength (hSLIsometry B))]

end LowDimensionalTopology.Geometry.Hyperbolic

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- An actual full-period covering word `A ^ n * B` bounds the full original
length of `A ^ n` from below. All three geodesics live on the same original
surface, and the same given matrices cover their given loops. -/
theorem OriginalClosedGeodesic.pow_length_le_sum_of_intersecting_cover_product
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q r s : OriginalClosedGeodesic M)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A B : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hAΓ : A ∈ Γ) (hBΓ : B ∈ Γ)
    (hA : realSLMobius A ≠ 1) (hB : realSLMobius B ≠ 1)
    (htA : 4 < (Matrix.trace A.val) ^ 2) (htB : 4 < (Matrix.trace B.val) ^ 2)
    {n : ℕ} (hn : 0 < n)
    (htAB : 4 < (Matrix.trace (A ^ n * B).val) ^ 2)
    (hq : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hr : LiZhongQC.Covers M.halfPlaneCover B r.toLoop)
    (hs : LiZhongQC.Covers M.halfPlaneCover (A ^ n * B) s.toLoop)
    (p : ℍ) (hpA : p ∈ (hHyperbolicAxis A hA htA).carrier)
    (hpB : p ∈ (hHyperbolicAxis B hB htB).carrier) :
    (n : ℝ) * q.length.toReal ≤ r.length.toReal + s.length.toReal := by
  have hneAB : realSLMobius (A ^ n * B) ≠ 1 := by
    intro h
    have he := hSL_trace_sq_of_projection_one (A ^ n * B) h
    linarith
  rw [q.length_eq_translationLength_of_covers hp A hAΓ htA hq,
    r.length_eq_translationLength_of_covers hp B hBΓ htB hr,
    s.length_eq_translationLength_of_covers hp (A ^ n * B)
      (Γ.mul_mem (Γ.pow_mem hAΓ n) hBΓ) htAB hs,
    ENNReal.toReal_ofReal (hHyperbolic_translationLength_pos A hA htA).le,
    ENNReal.toReal_ofReal (hHyperbolic_translationLength_pos B hB htB).le,
    ENNReal.toReal_ofReal (hHyperbolic_translationLength_pos (A ^ n * B) hneAB htAB).le]
  exact hTranslationLength_pow_le_sum_of_axes_meet A B hA hB htA htB hn htAB p hpA hpB

end LowDimensionalTopology.Geometry.Surfaces
