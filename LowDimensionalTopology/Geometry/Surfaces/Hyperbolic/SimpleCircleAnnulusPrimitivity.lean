module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.CyclicHyperbolicAnnulus
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.SimpleCirclePeriodicConnector
public import LowDimensionalTopology.Geometry.Fuchsian.Axis.SimpleDilationPrimitiveRoot
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.JordanCircleLogIncrement

/-!
# Primitivity of the original full circle traversal

The logarithmic annulus coordinate is applied to the supplied lifted
connector. Its fibers are powers of a positive dilation. Injectivity of the
original circle therefore gives an embedded planar circle in this coordinate.
Its nonzero logarithmic increment is one signed turn, forcing the original
covering element to generate the full endpoint stabilizer.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology UpperHalfPlane Pointwise OnePoint

namespace LowDimensionalTopology.Geometry.Fuchsian
open LowDimensionalTopology.Geometry.Hyperbolic
  LowDimensionalTopology.Geometry.Mobius
  LowDimensionalTopology.Geometry.Surfaces
  LowDimensionalTopology.Geometry.DiscreteGroups
  LowDimensionalTopology.Geometry.Auxiliary.Analysis

private theorem annulus_circle_fullTurn_injOn :
    InjOn (fun t : ℝ => Circle.exp (2 * Real.pi * t)) (Ico 0 1) := by
  intro s hs t ht he
  apply mul_left_cancel₀ (ne_of_gt Real.two_pi_pos)
  exact Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
    ⟨mul_nonneg Real.two_pi_pos.le hs.1,
      by simpa only [mul_one] using mul_lt_mul_of_pos_left hs.2 Real.two_pi_pos⟩
    ⟨mul_nonneg Real.two_pi_pos.le ht.1,
      by simpa only [mul_one] using mul_lt_mul_of_pos_left ht.2 Real.two_pi_pos⟩ he

private theorem embeddedCircle_of_closed_segment
    {β : ℝ → ℂ} (hβc : ContinuousOn β (Icc 0 1))
    (hβper : β 0 = β 1) (hβi : InjOn β (Ico 0 1)) :
    ∃ c : C(Circle, ℂ), Function.Injective c ∧
      (∀ t ∈ Icc (0 : ℝ) 1, c (Circle.exp (2 * Real.pi * t)) = β t) ∧
      range c = β '' Ico (0 : ℝ) 1 := by
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  have he (t : ℝ) : e (t : AddCircle (1 : ℝ)) = Circle.exp (2 * Real.pi * t) := by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    simp
  let c : C(Circle, ℂ) :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 β ∘ e.symm,
      (AddCircle.liftIco_zero_continuous hβper hβc).comp e.symm.continuous⟩
  have happ (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      c (Circle.exp (2 * Real.pi * t)) = β t := by
    change AddCircle.liftIco (1 : ℝ) 0 β
      (e.symm (Circle.exp (2 * Real.pi * t))) = β t
    rw [← he, e.symm_apply_apply]
    exact AddCircle.liftIco_zero_coe_apply ht
  have hrep (z : Circle) : ∃ t ∈ Ico (0 : ℝ) 1,
      Circle.exp (2 * Real.pi * t) = z := by
    let t := AddCircle.equivIco (1 : ℝ) 0 (e.symm z)
    refine ⟨t.val, by simpa only [zero_add] using t.property, ?_⟩
    rw [← he]
    simpa only [t, AddCircle.coe_equivIco] using e.apply_symm_apply z
  refine ⟨c, ?_, ?_, ?_⟩
  · intro z w hzw
    obtain ⟨s, hs, rfl⟩ := hrep z
    obtain ⟨t, ht, rfl⟩ := hrep w
    rw [happ s hs, happ t ht] at hzw
    exact congrArg (fun r : ℝ => Circle.exp (2 * Real.pi * r)) (hβi hs ht hzw)
  · intro t ht
    rcases lt_or_eq_of_le ht.2 with ht1 | rfl
    · exact happ t ⟨ht.1, ht1⟩
    · have hturn : Circle.exp (2 * Real.pi) = 1 := by simp
      simpa only [mul_one, mul_zero, Circle.exp_zero, hturn] using
        (happ 0 ⟨le_rfl, zero_lt_one⟩).trans hβper
  · ext z
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨t, ht, rfl⟩ := hrep w
      exact ⟨t, ht, (happ t ht).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Circle.exp (2 * Real.pi * t), happ t ht⟩

private theorem annulus_halfExp_sq (k : ℝ) :
    Real.exp (k / 2) ^ 2 = Real.exp k := by
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

private theorem annulus_halfExp_zpow (k : ℝ) (n : ℤ) :
    (((Real.exp (k / 2) : ℝ) : ℂ) ^ 2) ^ n = (Real.exp ((n : ℝ) * k) : ℂ) := by
  rw [← Complex.ofReal_pow, annulus_halfExp_sq]
  simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.exp_int_mul]

variable {H : Subgroup complexMobiusGroup} (P : HalfPlaneFuchsianGroup H)

/-- If the original full lifted circle closes by the `n`th power of a
positive dilation in the actual deck group, its nonzero exponent is one
signed full turn. The annulus circle and its injectivity are constructed
from the supplied original projection and embedded circle. -/
theorem HalfPlaneFuchsianGroup.dilation_circleLift_power_eq_one_or_neg
    (k : ℝ) (hk : 0 < k) (hBH : stableAxisDilation k ∈ H)
    (n : ℤ) (hn : n ≠ 0)
    {X : Type*} [TopologicalSpace X] (p : ℍ → X)
    (hp : letI := P.nativeAction
      ∀ (a : H) (z : ℍ), p (a • z) = p z)
    (c : C(Circle, X)) (hc : Function.Injective c)
    (γ : ℝ → ℍ) (hγ : ContinuousOn γ (Icc 0 1))
    (hproj : ∀ t ∈ Icc (0 : ℝ) 1,
      p (γ t) = c (Circle.exp (2 * Real.pi * t)))
    (hend : letI := P.nativeAction
      γ 1 = (⟨stableAxisDilation k, hBH⟩ : H) ^ n • γ 0) :
    n = 1 ∨ n = -1 := by
  let : MulAction H ℍ := P.nativeAction
  let lam := Real.exp (k / 2)
  have hlam : 1 < lam := Real.one_lt_exp_iff.mpr (by positivity)
  have hloglam : Real.log (lam ^ 2) = k := by
    rw [show lam ^ 2 = Real.exp k from annulus_halfExp_sq k, Real.log_exp]
  let β : ℝ → ℂ := fun t => dilationAnnulusCoordinate lam (γ t)
  have hβc : ContinuousOn β (Icc 0 1) :=
    continuous_subtype_val.comp_continuousOn
      ((dilationAnnulusMap_analytic hlam).continuous.comp_continuousOn hγ)
  have hpow (m : ℤ) : ((lam : ℂ) ^ 2) ^ m = (Real.exp ((m : ℝ) * k) : ℂ) :=
    annulus_halfExp_zpow k m
  have hendC : (γ 1 : ℂ) = (Real.exp ((n : ℝ) * k) : ℂ) * (γ 0 : ℂ) := by
    rw [hend]
    exact P.dilation_element_coe k ((⟨stableAxisDilation k, hBH⟩ : H) ^ n) n rfl (γ 0)
  have hβper : β 0 = β 1 := by
    apply (dilationAnnulusCoordinate_fiber hlam (γ 0) (γ 1)).mpr
    exact ⟨n, hendC.trans (congrArg (fun z : ℂ => z * (γ 0 : ℂ)) (hpow n).symm)⟩
  have hβi : InjOn β (Ico 0 1) := by
    intro s hs t ht he
    obtain ⟨m, hm⟩ := (dilationAnnulusCoordinate_fiber hlam (γ s) (γ t)).mp he
    let b : H := ⟨stableAxisDilation k, hBH⟩
    have hts : γ t = b ^ m • γ s := by
      apply UpperHalfPlane.ext
      rw [P.dilation_element_coe k (b ^ m) m rfl (γ s)]
      exact hm.trans (congrArg (fun z : ℂ => z * (γ s : ℂ)) (hpow m))
    have hct : c (Circle.exp (2 * Real.pi * s)) =
        c (Circle.exp (2 * Real.pi * t)) := by
      rw [← hproj s ⟨hs.1, hs.2.le⟩, ← hproj t ⟨ht.1, ht.2.le⟩, hts, hp]
    exact annulus_circle_fullTurn_injOn hs ht (hc hct)
  obtain ⟨d, hdi, hd, hdr⟩ := embeddedCircle_of_closed_segment hβc hβper hβi
  have hd0 (z : Circle) : d z ≠ 0 := by
    have hz : d z ∈ β '' Ico (0 : ℝ) 1 := hdr ▸ mem_range_self z
    obtain ⟨t, _ht, htd⟩ := hz
    have hnorm : 1 < ‖β t‖ := (dilationAnnulusMap lam hlam (γ t)).property.1
    intro he
    rw [htd, he, norm_zero] at hnorm
    exact (not_lt_of_ge zero_le_one) hnorm
  let L : ℝ → ℂ := fun t => (Real.log (dilationAnnulusRadius lam) : ℂ) +
    2 * Real.pi * Complex.I * Complex.log (γ t : ℂ) / (k : ℂ)
  have hlogγ : ContinuousOn (fun t => Complex.log (γ t : ℂ)) (Icc 0 1) :=
    (UpperHalfPlane.continuous_coe.comp_continuousOn hγ).clog
      (fun t _ht => (γ t).mem_slitPlane)
  have hL : ContinuousOn L (Icc 0 1) :=
    continuousOn_const.add ((continuousOn_const.mul hlogγ).div_const _)
  have hLe (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Complex.exp (L t) = d (Circle.exp (2 * Real.pi * t)) - 0 := by
    rw [sub_zero, hd t ht]
    change Complex.exp ((Real.log (dilationAnnulusRadius lam) : ℂ) +
      2 * Real.pi * Complex.I * Complex.log (γ t : ℂ) / (k : ℂ)) =
      dilationAnnulusCoordinate lam (γ t)
    rw [Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (lt_trans zero_lt_one (dilationAnnulusRadius_one_lt hlam))]
    simp only [dilationAnnulusCoordinate, hloglam]
  have hinc : L 1 - L 0 = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    dsimp only [L]
    rw [hendC, Complex.log_ofReal_mul (Real.exp_pos _) (γ 0).ne_zero, Real.log_exp]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hk.ne']
    ring
  have hturn : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hinc0 : L 1 - L 0 ≠ 0 := by
    rw [hinc]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hn) hturn
  rcases embeddedCircle_logIncrement_eq_or_neg d hdi hd0 hL hLe hinc0 with hpos | hneg
  · left
    rw [hinc] at hpos
    have hn' : (n : ℂ) = 1 :=
      mul_right_cancel₀ hturn (hpos.trans (one_mul _).symm)
    exact_mod_cast hn'
  · right
    rw [hinc] at hneg
    have hn' : (n : ℂ) = -1 :=
      mul_right_cancel₀ hturn (hneg.trans (neg_one_mul _).symm)
    exact_mod_cast hn'

/-- The element covering the supplied full embedded circle, rather than a
replacement root, generates its entire endpoint stabilizer in the original
group. -/
theorem HalfPlaneFuchsianGroup.dilation_isPrimitive_of_circleLift
    (l : ℝ) (hl : 0 < l) (hfH : stableAxisDilation l ∈ H)
    {X : Type*} [TopologicalSpace X] (p : ℍ → X)
    (hp : letI := P.nativeAction
      ∀ (a : H) (z : ℍ), p (a • z) = p z)
    (c : C(Circle, X)) (hc : Function.Injective c)
    (γ : ℝ → ℍ) (hγ : ContinuousOn γ (Icc 0 1))
    (hproj : ∀ t ∈ Icc (0 : ℝ) 1,
      p (γ t) = c (Circle.exp (2 * Real.pi * t)))
    (hend : letI := P.nativeAction
      γ 1 = (⟨stableAxisDilation l, hfH⟩ : H) • γ 0) :
    IsPrimitive H (stableAxisDilation l) := by
  let : MulAction H ℍ := P.nativeAction
  obtain ⟨k, hk, hK⟩ := P.dilation_endpoint_positive_generator l hl hfH
  have hBK : stableAxisDilation k ∈ mobiusBoundaryStabilizer H (0 : ℂ) := by
    rw [hK]
    exact Subgroup.mem_zpowers _
  have hBH := ((mem_mobiusBoundaryStabilizer H (0 : ℂ) _).mp hBK).1
  have hfK : stableAxisDilation l ∈ mobiusBoundaryStabilizer H (0 : ℂ) :=
    (mem_mobiusBoundaryStabilizer _ _ _).mpr ⟨hfH, mobiusScaling_zero _⟩
  rw [hK] at hfK
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hfK
  have hn0 : n ≠ 0 := by
    intro he
    rw [he, zpow_zero] at hn
    exact (stableAxisDilation_hyperbolic l hl).1.1 hn.symm
  have hsub : (⟨stableAxisDilation k, hBH⟩ : H) ^ n =
      (⟨stableAxisDilation l, hfH⟩ : H) := Subtype.ext hn
  have hendB : γ 1 = (⟨stableAxisDilation k, hBH⟩ : H) ^ n • γ 0 := by
    rw [hsub]
    exact hend
  have hpow := P.dilation_circleLift_power_eq_one_or_neg k hk hBH n hn0
    p hp c hc γ hγ hproj hendB
  have hsame : Subgroup.zpowers (stableAxisDilation l) =
      Subgroup.zpowers (stableAxisDilation k) := by
    rw [← hn]
    rcases hpow with rfl | rfl
    · simp only [zpow_one]
    · simp only [zpow_neg_one, Subgroup.zpowers_inv]
  refine (primitive_iff_of_hyperbolic (stableAxisDilation_hyperbolic l hl)).mpr
    ⟨hfH, ?_⟩
  intro z hz
  rcases (stableAxisDilation_fixed_iff l hl z).mp hz with rfl | rfl
  · exact hsame.trans hK.symm
  · exact (hsame.trans hK.symm).trans (P.dilation_endpoint_stabilizers_eq l hl hfH)

end LowDimensionalTopology.Geometry.Fuchsian
