module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerCurvatureSkew
public import LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerHolomorphicPlane
public import Mathlib.Analysis.Matrix.Order

/-!
# Reality of the original finite Kähler curvature contractions

Metric skewness makes the lowered diagonal pairings real. Symmetry of the
original Christoffel slots and a finite square-root frame of the positive
inverse metric then give the Ricci and scalar reality statements.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped ComplexConjugate ComplexOrder ContDiff Matrix MatrixOrder Matrix.Norms.Elementwise

namespace LowDimensionalTopology.Unproved.Teichmuller.FiniteKahlerCoordinateContract

theorem lowered_raise {n : ℕ} (H : Coeff n) (x : E n) (hH : IsUnit (H x))
    (r k l m : Fin n) :
    (∑ j, (H x)⁻¹ r j * lowered H x j k l m) = -conj (mixed H x r k m l) := by
  let v : Fin n → ℂ := fun a => conj (mixed H x a k m l)
  have hL : (fun j => lowered H x j k l m) = -(H x *ᵥ v) := by
    funext j
    rfl
  change ((H x)⁻¹ *ᵥ (fun j => lowered H x j k l m)) r = -(v r)
  simp only [hL, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hH),
    Matrix.one_mulVec, Pi.neg_apply]

theorem exists_inverseMetricFrame {n : ℕ} (H : Coeff n) (x : E n)
    (hH : (H x).PosDef) :
    ∃ b : Fin n → E n, ∀ j k,
      (∑ a, b a j * conj (b a k)) = (H x)⁻¹ k j := by
  let S := CFC.sqrt ((H x)⁻¹)
  have hS : S.PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ((H x)⁻¹))
  have hSS : S * S = (H x)⁻¹ :=
    CFC.sqrt_mul_sqrt_self ((H x)⁻¹) hH.inv.posSemidef.nonneg
  refine ⟨fun a j => S a j, fun j k => ?_⟩
  calc
    (∑ a, S a j * conj (S a k)) = ∑ a, S k a * S a j := by
      apply Finset.sum_congr rfl
      intro a _
      rw [show conj (S a k) = S k a from hS.isHermitian.apply k a]
      ring
    _ = (H x)⁻¹ k j := by
      change (S * S) k j = (H x)⁻¹ k j
      rw [hSS]

theorem lower4_inverseFrame_trace {n : ℕ} (H : Coeff n) (x : E n)
    (hunit : IsUnit (H x)) (b : Fin n → E n)
    (hb : ∀ j k, (∑ a, b a j * conj (b a k)) = (H x)⁻¹ k j)
    (hsym : ∀ j k l m, lowered H x j k l m = lowered H x j m l k) (v : E n) :
    (∑ a, lower4 H x (b a) (b a) v v) = -conj (ricciQ H x v) := by
  classical
  calc
    (∑ a, lower4 H x (b a) (b a) v v) =
        ∑ j, ∑ k, ∑ l, ∑ m, lowered H x j k l m *
          (∑ a, b a j * conj (b a k)) * v l * conj (v m) := by
      simp only [lower4, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = ∑ j, ∑ k, ∑ l, ∑ m,
        lowered H x j m l k * (H x)⁻¹ k j * v l * conj (v m) := by
      simp_rw [hb]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro m _
      rw [hsym j k l m]
    _ = ∑ k, ∑ l, ∑ m,
        (∑ j, (H x)⁻¹ k j * lowered H x j m l k) * v l * conj (v m) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ k, ∑ l, ∑ m, -conj (mixed H x k m k l) * v l * conj (v m) := by
      simp only [lowered_raise H x hunit]
    _ = -conj (ricciQ H x v) := by
      simp only [ricciQ, ricci, map_sum, map_mul, Complex.conj_conj, Finset.sum_mul,
        neg_mul, Finset.sum_neg_distrib]
      apply congrArg Neg.neg
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro k _
      ring

theorem bookScalar_eq_inverseFrame_trace {n : ℕ} (H : Coeff n) (x : E n)
    (b : Fin n → E n)
    (hb : ∀ j k, (∑ a, b a j * conj (b a k)) = (H x)⁻¹ k j) :
    bookScalar H x = ∑ a, ricciQ H x (b a) := by
  classical
  symm
  calc
    (∑ a, ricciQ H x (b a)) = ∑ j, ∑ k,
        ricci H x j k * (∑ a, b a j * conj (b a k)) := by
      simp only [ricciQ, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = bookScalar H x := by
      simp only [hb, bookScalar]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring

section Kahler

variable {n : ℕ} (domain : Set (E n)) (H : Coeff n)
    (hopen : IsOpen domain) (hH : ContDiffOn ℝ ∞ H domain)
    (hpos : ∀ x ∈ domain, (H x).PosDef)
    (hclosed : ∀ x ∈ domain, ∀ u v w : E n,
      fderiv ℝ (fun t => omega H t v w) x u -
        fderiv ℝ (fun t => omega H t u w) x v +
        fderiv ℝ (fun t => omega H t u v) x w = 0)

include hopen hH hpos hclosed

/-- The lowered diagonal pairings of the original tensor are real. -/
theorem lower4_self_im_zero (x : E n) (hx : x ∈ domain) (u v : E n) :
    (lower4 H x u u v v).im = 0 := by
  have hcurv := realCurvature_eq_mixed domain H hopen hH hpos hclosed x hx
  have hskew := realCurvature_metric_skew domain H hopen hH hpos x hx
    v (Complex.I • v) u u
  rw [metric_symm H x (realCurvature H x v (Complex.I • v) u) u
    (hpos x hx).isHermitian] at hskew
  have hreal : (hermitian H x u (realCurvature H x v (Complex.I • v) u)).re = 0 := by
    simp only [metric] at hskew
    linarith
  have hself : realCurvature H x v v u = 0 := by simp [realCurvature]
  have hzero : hermitian H x u 0 = 0 := by simp [hermitian]
  rw [lower4_from_curvature_pairings H x hcurv u u v v, hself, hzero]
  simp [Complex.mul_im, hreal]

omit hpos in
theorem lowered_anti_symm (x : E n) (hx : x ∈ domain) (j k l m : Fin n) :
    lowered H x j k l m = lowered H x j m l k := by
  have hgamma (r : Fin n) : (fun y => gamma H y r k m) =ᶠ[𝓝 x]
      (fun y => gamma H y r m k) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    have hd : DifferentiableAt ℝ (metricOperator H) y :=
      ((contDiffOn_metricOperator H domain hH).contDiffAt
        (hopen.mem_nhds hy)).differentiableAt (by simp)
    unfold gamma
    apply Finset.sum_congr rfl
    intro q _
    rw [dz_coefficient_symm_of_cyclic H y hd (hclosed y hy) k m q]
  have hmixed (r : Fin n) : mixed H x r k m l = mixed H x r m k l := by
    unfold mixed dbar
    rw [(hgamma r).fderiv_eq (𝕜 := ℝ)]
  unfold lowered
  simp only [hmixed]

/-- The original Ricci quadratic expression is real, by contraction
against a finite square-root frame of the positive inverse metric. -/
theorem ricciQ_im_zero (x : E n) (hx : x ∈ domain) (v : E n) :
    (ricciQ H x v).im = 0 := by
  obtain ⟨b, hb⟩ := exists_inverseMetricFrame H x (hpos x hx)
  have ht := lower4_inverseFrame_trace H x (hpos x hx).isUnit b hb
    (lowered_anti_symm domain H hopen hH hclosed x hx) v
  have hi := congrArg Complex.im ht
  rw [show (∑ a, lower4 H x (b a) (b a) v v).im =
      ∑ a, (lower4 H x (b a) (b a) v v).im from map_sum Complex.imCLM _ _] at hi
  simp only [lower4_self_im_zero domain H hopen hH hpos hclosed x hx,
    Finset.sum_const_zero, Complex.neg_im, Complex.conj_im, neg_neg] at hi
  exact hi.symm

/-- The original inverse-metric scalar contraction is real. -/
theorem bookScalar_im_zero (x : E n) (hx : x ∈ domain) : (bookScalar H x).im = 0 := by
  obtain ⟨b, hb⟩ := exists_inverseMetricFrame H x (hpos x hx)
  rw [bookScalar_eq_inverseFrame_trace H x b hb]
  rw [show (∑ a, ricciQ H x (b a)).im = ∑ a, (ricciQ H x (b a)).im from
    map_sum Complex.imCLM _ _]
  simp only [ricciQ_im_zero domain H hopen hH hpos hclosed x hx, Finset.sum_const_zero]

end Kahler

end LowDimensionalTopology.Unproved.Teichmuller.FiniteKahlerCoordinateContract
