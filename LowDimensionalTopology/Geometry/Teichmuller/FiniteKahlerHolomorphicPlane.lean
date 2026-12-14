module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerMixedCurvature

/-!
# Lowered curvature pairings and the actual holomorphic plane quotient

These finite sums use the original lowered tensor and the factor-two real
metric. The pairing calculation generalizes the existing native-coordinate
calculation in `OriginalWPDeformedReferenceComplexCurvature`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped ComplexConjugate ComplexOrder ContDiff Matrix.Norms.Elementwise

namespace LowDimensionalTopology.Unproved.Teichmuller.FiniteKahlerCoordinateContract

theorem hermitian_conj {n : ℕ} (H : Coeff n) (x : E n)
    (hH : (H x).IsHermitian) (u v : E n) :
    conj (hermitian H x u v) = hermitian H x v u := by
  classical
  unfold hermitian
  simp only [map_sum, map_mul, Complex.conj_conj]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [show conj (H x k j) = H x j k from hH.apply j k]
  ring

theorem hermitian_I_left {n : ℕ} (H : Coeff n) (x u v : E n) :
    hermitian H x (Complex.I • u) v = Complex.I * hermitian H x u v := by
  classical
  unfold hermitian
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem hermitian_I_right {n : ℕ} (H : Coeff n) (x u v : E n) :
    hermitian H x u (Complex.I • v) = -Complex.I * hermitian H x u v := by
  classical
  unfold hermitian
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_I, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem hermitian_from_metric {n : ℕ} (H : Coeff n) (x : E n)
    (hH : (H x).IsHermitian) (u v : E n) :
    hermitian H x u v =
      ((metric H x v u : ℂ) - Complex.I * (metric H x v (Complex.I • u) : ℂ)) / 2 := by
  have hc := (hermitian_conj H x hH u v).symm
  simp only [metric, hermitian_I_right, hc]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

theorem lower4_I_second {n : ℕ} (H : Coeff n) (x p w u v : E n) :
    lower4 H x p (Complex.I • w) u v = -Complex.I * lower4 H x p w u v := by
  classical
  unfold lower4
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_I, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem lower4_I_last {n : ℕ} (H : Coeff n) (x p w u v : E n) :
    lower4 H x p w u (Complex.I • v) = -Complex.I * lower4 H x p w u v := by
  classical
  unfold lower4
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_I, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem lower4_I_third {n : ℕ} (H : Coeff n) (x p w u v : E n) :
    lower4 H x p w (Complex.I • u) v = Complex.I * lower4 H x p w u v := by
  classical
  unfold lower4
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem curvature_pairing_difference {n : ℕ} (H : Coeff n) (x : E n)
    (hcurv : ∀ (u v w : E n) (j : Fin n),
      realCurvature H x u v w j = ∑ k, ∑ l, ∑ m,
        mixed H x j k l m * w k * (u l * conj (v m) - v l * conj (u m)))
    (p u v w : E n) :
    hermitian H x p (realCurvature H x u v w) =
      lower4 H x p w u v - lower4 H x p w v u := by
  classical
  have hswap (r : Fin n) : realCurvature H x u v w r =
      ∑ k, ∑ l, ∑ m, mixed H x r k m l * w k *
        (u m * conj (v l) - v m * conj (u l)) := by
    rw [hcurv]
    apply Finset.sum_congr rfl
    intro k _
    exact Finset.sum_comm
  calc
    _ = ∑ j, ∑ r, ∑ k, ∑ l, ∑ m,
        p j * H x j r * conj (mixed H x r k m l) *
          conj (w k) * (conj (u m) * v l - conj (v m) * u l) := by
      unfold hermitian
      simp only [hswap, map_sum, map_mul, map_sub, Complex.conj_conj, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro m _
      ring
    _ = ∑ j, ∑ k, ∑ l, ∑ m, ∑ r,
        p j * H x j r * conj (mixed H x r k m l) *
          conj (w k) * (conj (u m) * v l - conj (v m) * u l) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_comm]
    _ = ∑ j, ∑ k, ∑ l, ∑ m,
        (lowered H x j k l m * p j * conj (w k) * u l * conj (v m) -
          lowered H x j k l m * p j * conj (w k) * v l * conj (u m)) := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro m _
      unfold lowered
      simp only [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = _ := by simp only [lower4, Finset.sum_sub_distrib]

theorem lower4_from_curvature_pairings {n : ℕ} (H : Coeff n) (x : E n)
    (hcurv : ∀ (u v w : E n) (j : Fin n),
      realCurvature H x u v w j = ∑ k, ∑ l, ∑ m,
        mixed H x j k l m * w k * (u l * conj (v m) - v l * conj (u m)))
    (u v w s : E n) :
    lower4 H x u v w s =
      (hermitian H x u (realCurvature H x w s v) +
        Complex.I * hermitian H x u (realCurvature H x w (Complex.I • s) v)) / 2 := by
  have hd := curvature_pairing_difference H x hcurv u w s v
  have hi := curvature_pairing_difference H x hcurv u w (Complex.I • s) v
  rw [lower4_I_last, lower4_I_third] at hi
  rw [hd, hi]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem holomorphicPlane_quotient_of_mixed {n : ℕ} (H : Coeff n) (x : E n)
    (hH : (H x).IsHermitian)
    (hcurv : ∀ (u v w : E n) (j : Fin n),
      realCurvature H x u v w j = ∑ k, ∑ l, ∑ m,
        mixed H x j k l m * w k * (u l * conj (v m) - v l * conj (u m)))
    (v : E n) :
    metric H x (realCurvature H x v (Complex.I • v) (Complex.I • v)) v /
      (metric H x v v * metric H x (Complex.I • v) (Complex.I • v) -
        (metric H x v (Complex.I • v)) ^ 2) =
      -(lower4 H x v v v v).re / (hermitian H x v v).re ^ 2 := by
  have hself : (hermitian H x v v).im = 0 := by
    have hh := congrArg Complex.im (hermitian_conj H x hH v v)
    simp only [Complex.conj_im] at hh
    linarith
  have hII : hermitian H x (Complex.I • v) (Complex.I • v) =
      hermitian H x v v := by
    rw [hermitian_I_left, hermitian_I_right]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hpair : hermitian H x v
      (realCurvature H x v (Complex.I • v) (Complex.I • v)) =
      (-2 : ℂ) * lower4 H x v v v v := by
    rw [curvature_pairing_difference H x hcurv,
      lower4_I_second, lower4_I_second, lower4_I_last, lower4_I_third]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hnum : metric H x (realCurvature H x v (Complex.I • v) (Complex.I • v)) v =
      -4 * (lower4 H x v v v v).re := by
    rw [metric_symm H x _ v hH]
    unfold metric
    rw [hpair]
    simp [Complex.mul_re]
    ring
  have hden : metric H x v v * metric H x (Complex.I • v) (Complex.I • v) -
      (metric H x v (Complex.I • v)) ^ 2 = 4 * (hermitian H x v v).re ^ 2 := by
    unfold metric
    rw [hII, hermitian_I_right]
    simp [Complex.mul_re, hself]
    ring
  rw [hnum, hden]
  calc
    (-4 * (lower4 H x v v v v).re) / (4 * (hermitian H x v v).re ^ 2) =
        (4 * -(lower4 H x v v v v).re) / (4 * (hermitian H x v v).re ^ 2) := by ring
    _ = _ := mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)

/-- The exact holomorphic-plane quotient in the original contract, with
the actual mixed formula supplied by the finite Koszul computation. -/
theorem holomorphicPlane_quotient {n : ℕ} (domain : Set (E n)) (H : Coeff n)
    (hopen : IsOpen domain) (hH : ContDiffOn ℝ ∞ H domain)
    (hpos : ∀ x ∈ domain, (H x).PosDef)
    (hclosed : ∀ x ∈ domain, ∀ u v w : E n,
      fderiv ℝ (fun t => omega H t v w) x u -
        fderiv ℝ (fun t => omega H t u w) x v +
        fderiv ℝ (fun t => omega H t u v) x w = 0)
    (x : E n) (hx : x ∈ domain) (v : E n) :
    metric H x (realCurvature H x v (Complex.I • v) (Complex.I • v)) v /
      (metric H x v v * metric H x (Complex.I • v) (Complex.I • v) -
        (metric H x v (Complex.I • v)) ^ 2) =
      -(lower4 H x v v v v).re / (hermitian H x v v).re ^ 2 :=
  holomorphicPlane_quotient_of_mixed H x (hpos x hx).isHermitian
    (realCurvature_eq_mixed domain H hopen hH hpos hclosed x hx) v

end LowDimensionalTopology.Unproved.Teichmuller.FiniteKahlerCoordinateContract
