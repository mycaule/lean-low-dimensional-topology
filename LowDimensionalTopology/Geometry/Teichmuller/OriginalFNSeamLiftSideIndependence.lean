/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNSeamSideWitness
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.AxisSideOrientation
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicSLCoordinate
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleCuffLiftAxis
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularReflectedOriginalGeodesics

/-! The sign of an actual seam lift is independent of the chosen lift
in a fixed positive full-period coordinate. A deck transformation taking
one point of the embedded cuff axis back to the axis preserves its whole
line. The antidiagonal branch would have trace zero, which the genuine
closed-surface uniformization excludes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian

/-- A real SL deck transformation preserving the actual vertical axis
in a closed-surface uniformization preserves both strict physical sides. -/
theorem uniformization_vertical_deck_re_sign
    {X : Type} [TopologicalSpace X] [CompactSpace X] [ChartedSpace ℂ X]
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X}
    (hp : LiZhongQC.IsUniformization Γ p)
    (G : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hG : G ∈ Γ)
    (haxis : ∀ z : ℍ, z.re = 0 → (G • z).re = 0) (z : ℍ) :
    ((G • z).re < 0 ↔ z.re < 0) ∧ (0 < (G • z).re ↔ 0 < z.re) := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ G
  have hcases := realGL_vertical_axis_matrix_cases g
    (haxis (metricProbe 0 1 (by norm_num)) rfl)
    (haxis (metricProbe 0 2 (by norm_num)) rfl)
  rcases hcases with ⟨h00, h11⟩ | ⟨h01, h10⟩
  · have ht : Matrix.trace G.val = 0 := by
      change G.val 0 0 = 0 at h00
      change G.val 1 1 = 0 at h11
      simp only [Matrix.trace_fin_two, h00, h11, zero_add]
    have hne : G ≠ 1 := by
      intro h
      rw [h] at ht
      norm_num [Matrix.trace_fin_two] at ht
    have hneg : G ≠ -1 := by
      intro h
      rw [h] at ht
      norm_num [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_fin_two] at ht
    have hh := LiZhongQC.s27f_hyp hp hG hne hneg
    have habs : 2 < |Matrix.trace G.val| := by
      simpa only [LiZhongQC.IsHyperbolic, LiZhongQC.slTrace, Matrix.trace_fin_two] using hh
    rw [ht] at habs
    norm_num at habs
  · change G.val 0 1 = 0 at h01
    change G.val 1 0 = 0 at h10
    have hdet : G.val 0 0 * G.val 1 1 = 1 := by
      simpa only [Matrix.det_fin_two, h01, h10, zero_mul, sub_zero] using G.property
    have hk : 0 < G.val 0 0 / G.val 1 1 := by
      apply (div_pos_iff).mpr
      apply (mul_pos_iff).mp
      rw [hdet]
      exact zero_lt_one
    have hform : ((G • z : ℍ) : ℂ) = ((G.val 0 0 / G.val 1 1 : ℝ) : ℂ) * z := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      simp only [Algebra.algebraMap_self_apply, h01, h10, Complex.ofReal_zero,
        zero_mul, zero_add, add_zero, Complex.ofReal_div]
      ring
    have hre : (G • z).re = (G.val 0 0 / G.val 1 1) * z.re := by
      have he := congrArg Complex.re hform
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, UpperHalfPlane.coe_re] using he
    rw [hre]
    constructor
    · simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hk :
        (G.val 0 0 / G.val 1 1) * z.re < (G.val 0 0 / G.val 1 1) * 0 ↔ z.re < 0)
    · simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hk :
        (G.val 0 0 / G.val 1 1) * 0 < (G.val 0 0 / G.val 1 1) * z.re ↔ 0 < z.re)

/-- Two actual lifts of the same given path starting on the same
positively normalized embedded full cuff axis have the same physical
side at every parameter. No common initial point is required. -/
theorem original_normalized_path_lifts_same_side
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (s : ℝ) (hs : 0 < s)
    (hAΓ : A ∈ Γ) (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (α : C(I, X)) (v w : C(I, ℍ))
    (hv : ∀ t, LiZhongQC.adjustProjection M.halfPlaneCover Q (v t) = α t)
    (hw : ∀ t, LiZhongQC.adjustProjection M.halfPlaneCover Q (w t) = α t)
    (hv0 : (v 0).re = 0) (hw0 : (w 0).re = 0) (t : I) :
    ((v t).re < 0 ↔ (w t).re < 0) ∧ (0 < (v t).re ↔ 0 < (w t).re) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.compactSpace
  let p := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let ΓQ := LiZhongQC.conjGroup Γ Q
  have hpQ : LiZhongQC.IsUniformization ΓQ p :=
    LiZhongQC.adjustProjection_isUniformization hp Q
  obtain ⟨G, hG, hG0⟩ := (hpQ.2.2.2 (v 0) (w 0)).mp ((hv 0).trans (hw 0).symm)
  have hGdeck := LiZhongQC.s30a_p_smul hpQ hG
  have hwhole : (fun u : I => G • v u) = w := by
    apply hpQ.1.eq_of_comp_eq ((continuous_const_smul G).comp v.continuous) w.continuous
      (funext fun u => (hGdeck (v u)).trans ((hv u).trans (hw u).symm)) 0 hG0
  obtain ⟨N, hN, _hNgroup⟩ := M.exists_adjusted_halfPlane_model Q
  obtain ⟨r, hr, _hprefix, _hlength⟩ := M.exists_image_original_closed_geodesic
    N (ContinuousMap.id X) (hSLIsometry Q) (fun u => by
      change N.halfPlaneCover (Q • u) = M.halfPlaneCover u
      rw [hN, inv_smul_smul]) q
  have hrfun : r.curve = q.curve := funext hr
  have hrsimple : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) := by
    have he (u : AddCircle (1 : ℝ)) : r.periodic.lift u = q.periodic.lift u := by
      induction u using QuotientAddGroup.induction_on with
      | H u => exact hr u
    exact fun a b h => hq ((he a).symm.trans (h.trans (he b)))
  let L := HalfPlaneLine.vertical 0
  have htrace : range r.curve = N.halfPlaneCover '' L.carrier := by
    rw [hrfun, q.trace_eq_normalized_vertical_image hp A Q s hs hAΓ hcov hQA]
    exact congrArg (fun f : ℍ → X => f '' L.carrier) (funext hN).symm
  have hdeckN (u : ℍ) : N.halfPlaneCover (G • u) = N.halfPlaneCover u := by
    rw [hN, hN]
    exact hGdeck u
  let K := L.realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ G)
  have hwK : w 0 ∈ K.carrier := by
    rw [HalfPlaneLine.realGLMap_carrier]
    exact ⟨v 0, hv0, hG0⟩
  have hKtrace : N.halfPlaneCover '' K.carrier ⊆ range r.curve := by
    rintro _ ⟨u, hu, rfl⟩
    rw [HalfPlaneLine.realGLMap_carrier] at hu
    obtain ⟨z, hz, rfl⟩ := hu
    change N.halfPlaneCover (G • z) ∈ range r.curve
    rw [hdeckN]
    exact htrace.symm.le ⟨z, hz, rfl⟩
  have hKL : K = L := r.complete_lift_line_unique hrsimple K L (w 0)
    hwK hw0 hKtrace htrace.symm.le
  have haxis (z : ℍ) (hz : z.re = 0) : (G • z).re = 0 := by
    have hm : G • z ∈ K.carrier := by
      rw [HalfPlaneLine.realGLMap_carrier]
      exact mem_image_of_mem _ hz
    exact (congrArg HalfPlaneLine.carrier hKL).le hm
  have hsign := uniformization_vertical_deck_re_sign hpQ G hG haxis (v t)
  rw [← congrFun hwhole t]
  exact ⟨hsign.1.symm, hsign.2.symm⟩

end LowDimensionalTopology.Geometry.Teichmuller
