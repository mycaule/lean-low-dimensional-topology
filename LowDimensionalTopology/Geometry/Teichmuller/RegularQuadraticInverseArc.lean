/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.External.LiZhongQC.Ch07.S25_QuadraticDifferentials
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! Regular parametrizations of the actual straight segments in a natural
coordinate. The one-sided derivatives are nonzero at both retained ends,
as required by a genuine quadratic polygon. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Complex
open scoped Topology ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

open LiZhongQC

/-- A fixed nonzero quadratic velocity product gives a straight arc in
the original coefficient, with its actual regular real parameter. -/
theorem isPhiStraightArc_of_constant_quadratic_velocity
    {φ : ℂ → ℂ} {c : ℝ → ℂ} {w : ℂ} (hw : w ≠ 0)
    (hc : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ c t ∧ deriv c t ≠ 0 ∧
      φ (c t) * deriv c t ^ 2 = w) : IsPhiStraightArc φ c 0 1 := by
  have hphase : w * exp (-(arg w : ℂ) * I) = (‖w‖ : ℂ) := by
    calc
      w * exp (-(arg w : ℂ) * I) =
          ((‖w‖ : ℂ) * exp ((arg w : ℂ) * I)) * exp (-(arg w : ℂ) * I) := by
            rw [norm_mul_exp_arg_mul_I]
      _ = (‖w‖ : ℂ) := by rw [mul_assoc, ← exp_add]; simp
  refine ⟨arg w, ?_⟩
  intro t ht
  obtain ⟨hd, hdne, heq⟩ := hc t ht
  refine ⟨hd, hdne, heq ▸ hw, ?_⟩
  rw [heq, hphase]
  exact arg_ofReal_of_nonneg (norm_nonneg w)

/-- Positive real scaling of one nonzero quadratic velocity retains its
phase, including the radial powers at a genuine zero. -/
theorem isPhiStraightArc_of_positive_quadratic_velocity_ray
    {φ : ℂ → ℂ} {c : ℝ → ℂ} {w : ℂ} (hw : w ≠ 0)
    (hc : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ c t ∧ deriv c t ≠ 0 ∧
      ∃ ρ : ℝ, 0 < ρ ∧ φ (c t) * deriv c t ^ 2 = (ρ : ℂ) * w) :
    IsPhiStraightArc φ c 0 1 := by
  have hphase : w * exp (-(arg w : ℂ) * I) = (‖w‖ : ℂ) := by
    calc
      w * exp (-(arg w : ℂ) * I) =
          ((‖w‖ : ℂ) * exp ((arg w : ℂ) * I)) * exp (-(arg w : ℂ) * I) := by
            rw [norm_mul_exp_arg_mul_I]
      _ = (‖w‖ : ℂ) := by rw [mul_assoc, ← exp_add]; simp
  refine ⟨arg w, ?_⟩
  intro t ht
  obtain ⟨hd, hdne, ρ, hρ, heq⟩ := hc t ht
  refine ⟨hd, hdne, heq ▸ mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') hw, ?_⟩
  rw [heq, mul_assoc, hphase, ← Complex.ofReal_mul]
  exact arg_ofReal_of_nonneg (mul_nonneg hρ.le (norm_nonneg w))

/-- The inverse natural coordinate parametrizes a genuine regular smooth
straight arc on every nondegenerate affine segment in its actual image. -/
theorem inverseNaturalCoordinate_affine_regular_arc
    {φ ξ χ : ℂ → ℂ} {W : Set ℂ}
    (himage : IsOpen (ξ '' W))
    (hlaw : ∀ z ∈ W, deriv ξ z ^ 2 = φ z ∧ deriv ξ z ≠ 0)
    (hinverse : ∀ w ∈ ξ '' W, χ w ∈ W ∧ ξ (χ w) = w ∧
      HasDerivAt χ (deriv ξ (χ w))⁻¹ w)
    {a b : ℂ} (hab : a ≠ b)
    (hsegment : segment ℝ a b ⊆ ξ '' W) :
    let c : ℝ → ℂ := χ ∘ AffineMap.lineMap a b
    ContDiffOn ℝ ∞ c (Icc 0 1) ∧ InjOn c (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, derivWithin c (Icc 0 1) t ≠ 0) ∧
      IsPhiStraightArc φ c 0 1 := by
  let A : ℝ → ℂ := AffineMap.lineMap a b
  let c : ℝ → ℂ := χ ∘ A
  have hA (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : A t ∈ ξ '' W :=
    hsegment (lineMap_mem_segment ℝ a b ht)
  have hχsm : ContDiffOn ℝ ∞ χ (ξ '' W) :=
    ((show DifferentiableOn ℂ χ (ξ '' W) from fun w hw =>
      (hinverse w hw).2.2.differentiableAt.differentiableWithinAt).contDiffOn
        himage).restrict_scalars ℝ
  have hAsm : ContDiff ℝ ∞ A := by
    change ContDiff ℝ ∞ (fun t : ℝ => t • (b - a) + a)
    fun_prop
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt c ((b - a) * (deriv ξ (c t))⁻¹) t := by
    simpa only [c, A, Function.comp_apply, smul_eq_mul] using
      ((hinverse (A t) (hA t ht)).2.2.scomp t
        (AffineMap.hasDerivAt_lineMap (a := a) (b := b) (x := t) (𝕜 := ℝ)))
  have hderivNe (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (b - a) * (deriv ξ (c t))⁻¹ ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hab.symm)
      (inv_ne_zero ((hlaw _ (hinverse (A t) (hA t ht)).1).2))
  have hsm : ContDiffOn ℝ ∞ c (Icc 0 1) := hχsm.comp hAsm.contDiffOn hA
  refine ⟨hsm, ?_, ?_, ?_⟩
  · intro s hs t ht heq
    have hh := congrArg ξ heq
    change ξ (χ (A s)) = ξ (χ (A t)) at hh
    rw [(hinverse _ (hA s hs)).2.1, (hinverse _ (hA t ht)).2.1] at hh
    exact AffineMap.lineMap_injective ℝ hab hh
  · intro t ht
    rw [(hd t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    exact hderivNe t ht
  · apply isPhiStraightArc_of_constant_quadratic_velocity
      (pow_ne_zero 2 (sub_ne_zero.mpr hab.symm))
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    refine ⟨(hd t ht').differentiableAt, by rw [(hd t ht').deriv]; exact hderivNe t ht', ?_⟩
    rw [(hd t ht').deriv]
    change φ (c t) * ((b - a) * (deriv ξ (c t))⁻¹) ^ 2 = (b - a) ^ 2
    have hcoeff : deriv ξ (c t) ^ 2 = φ (c t) :=
      (hlaw _ (hinverse _ (hA t ht')).1).1
    rw [← hcoeff]
    have hn : deriv ξ (c t) ≠ 0 := (hlaw _ (hinverse _ (hA t ht')).1).2
    field_simp [hn]

/-- A straight radial segment in the ordinary zero coordinate has a
regular smooth parametrization through its zero endpoint. The original
coefficient has exactly its true fixed quadratic phase on the open side. -/
theorem inverseQuadraticNormalCoordinate_radial_regular_arc
    {φ ξ χ : ℂ → ℂ} {W : Set ℂ} (m : ℕ)
    (himage : IsOpen (ξ '' W))
    (hlaw : ∀ z ∈ W,
      φ z = (((m : ℂ) + 2) / 2) ^ 2 * ξ z ^ m * deriv ξ z ^ 2 ∧ deriv ξ z ≠ 0)
    (hinverse : ∀ w ∈ ξ '' W, χ w ∈ W ∧ ξ (χ w) = w ∧
      HasDerivAt χ (deriv ξ (χ w))⁻¹ w)
    {η : ℂ} (hη : η ≠ 0) (hsegment : segment ℝ 0 η ⊆ ξ '' W) :
    let c : ℝ → ℂ := χ ∘ AffineMap.lineMap 0 η
    ContDiffOn ℝ ∞ c (Icc 0 1) ∧ InjOn c (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, derivWithin c (Icc 0 1) t ≠ 0) ∧
      IsPhiStraightArc φ c 0 1 := by
  let A : ℝ → ℂ := AffineMap.lineMap 0 η
  let c : ℝ → ℂ := χ ∘ A
  have hA (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : A t ∈ ξ '' W :=
    hsegment (lineMap_mem_segment ℝ 0 η ht)
  have hregular := inverseNaturalCoordinate_affine_regular_arc
    (φ := fun z => deriv ξ z ^ 2) himage
    (fun z hz => ⟨rfl, (hlaw z hz).2⟩) hinverse hη.symm hsegment
  refine ⟨hregular.1, hregular.2.1, hregular.2.2.1, ?_⟩
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt c (η * (deriv ξ (c t))⁻¹) t := by
    simpa only [c, A, Function.comp_apply, smul_eq_mul, sub_zero] using
      ((hinverse (A t) (hA t ht)).2.2.scomp t
        (AffineMap.hasDerivAt_lineMap (a := (0 : ℂ)) (b := η) (x := t) (𝕜 := ℝ)))
  apply isPhiStraightArc_of_positive_quadratic_velocity_ray (pow_ne_zero (m + 2) hη)
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  have hn : deriv ξ (c t) ≠ 0 := (hlaw _ (hinverse _ (hA t ht')).1).2
  refine ⟨(hd t ht').differentiableAt, by
    rw [(hd t ht').deriv]
    exact mul_ne_zero hη (inv_ne_zero hn),
    (((m : ℝ) + 2) / 2) ^ 2 * t ^ m,
      mul_pos (sq_pos_of_pos (by positivity)) (pow_pos ht.1 m), ?_⟩
  have hcoeff : φ (c t) =
      (((m : ℂ) + 2) / 2) ^ 2 * ξ (c t) ^ m * deriv ξ (c t) ^ 2 :=
    (hlaw _ (hinverse _ (hA t ht')).1).1
  have hξc : ξ (c t) = A t := (hinverse _ (hA t ht')).2.1
  have hAt : A t = (t : ℂ) * η := by
    simp only [A, AffineMap.lineMap_apply_module', sub_zero, Complex.real_smul, add_zero]
  rw [(hd t ht').deriv, hcoeff, hξc, hAt, mul_pow, pow_add]
  push_cast
  field_simp [hn]

end LowDimensionalTopology.Geometry.Teichmuller
