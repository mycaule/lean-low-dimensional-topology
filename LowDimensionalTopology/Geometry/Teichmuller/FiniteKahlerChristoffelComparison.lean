module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerClosedCoefficients
public import LowDimensionalTopology.Geometry.Teichmuller.FiniteHermitianConnection
public import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# The real Koszul connection and the complex Christoffel coefficients

Closedness and Hermitian metric compatibility identify the original real
Koszul vector with the raised complex derivative array. The comparison
retains the original finite metric, its normalization and its inverse
index convention.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped ComplexConjugate ComplexOrder ContDiff Matrix Matrix.Norms.Elementwise

namespace LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerCoordinateContract
open Geometry.Teichmuller.HolomorphicNormalCoordinates

theorem hermitian_eq_pairing {n : ℕ} (H : Coeff n) (x u v : E n) :
    hermitian H x u v = pairing (H x) u v := by
  unfold hermitian pairing
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem fderiv_metric_eq_coefficient_sum {n : ℕ} (H : Coeff n) (x : E n)
    (hH : ∀ j k, DifferentiableAt ℝ (fun t => H t j k) x) (w u v : E n) :
    fderiv ℝ (fun t => metric H t u v) x w =
      2 * (∑ j, ∑ k, u j * conj (v k) *
        fderiv ℝ (fun t => H t j k) x w).re := by
  let D : E n →L[ℝ] ℂ := ∑ j, ∑ k,
    (u j * conj (v k)) • fderiv ℝ (fun t => H t j k) x
  have hs : HasFDerivAt (fun t => pairing (H t) u v) D x :=
    HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
        (hH j k).hasFDerivAt.const_mul (u j * conj (v k))))
  have hd : HasFDerivAt (fun t => metric H t u v)
      ((2 : ℝ) • Complex.reCLM.comp D) x := by
    simpa only [metric, hermitian_eq_pairing, Function.comp_def, Complex.reCLM_apply] using
      (Complex.reCLM.hasFDerivAt.comp x hs).const_mul (2 : ℝ)
  simpa only [D, _root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply, smul_eq_mul] using
    congrArg (fun L : E n →L[ℝ] ℝ => L w) hd.fderiv

theorem I_smul_basis {n : ℕ} (j : Fin n) :
    Complex.I • (basis j : E n) = Pi.single j Complex.I := by
  ext k
  by_cases hk : k = j <;> simp [basis, hk]

theorem holSlot_fderiv_eq_dz {n : ℕ} (f : E n → ℂ) (l : Fin n) (x : E n) :
    holSlot (fderiv ℝ f x) l = dz f l x := by
  unfold holSlot dz
  rw [I_smul_basis]
  rfl

/-- The original raised-index array contracts back to the original
holomorphic coefficient derivative. -/
theorem gamma_contract {n : ℕ} (H : Coeff n) (x : E n) (hH : IsUnit (H x))
    (k l r : Fin n) :
    (∑ j, gamma H x j k l * H x j r) = dz (fun t => H t k r) l x := by
  let d : Fin n → ℂ := fun m => dz (fun t => H t k m) l x
  have hG : (fun j => gamma H x j k l) = d ᵥ* (H x)⁻¹ := by
    funext j
    change (∑ m, (H x)⁻¹ m j * d m) = ∑ m, d m * (H x)⁻¹ m j
    simp only [mul_comm]
  change ((fun j => gamma H x j k l) ᵥ* H x) r = d r
  rw [hG, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hH),
    Matrix.vecMul_one]

/-- The original real Koszul connection is the complex bilinear map
formed from the original Christoffel array. All hypotheses are the
regularity, positivity and cyclic closedness in the original contract. -/
theorem koszul_eq_connectionBilinear {n : ℕ} (domain : Set (E n)) (H : Coeff n)
    (hopen : IsOpen domain) (hH : ContDiffOn ℝ ∞ H domain)
    (hpos : ∀ x ∈ domain, (H x).PosDef)
    (hclosed : ∀ x ∈ domain, ∀ u v w : E n,
      fderiv ℝ (fun t => omega H t v w) x u -
        fderiv ℝ (fun t => omega H t u w) x v +
        fderiv ℝ (fun t => omega H t u v) x w = 0)
    (x : E n) (hx : x ∈ domain) (u v : E n) :
    koszul H x u v = connectionBilinear (gamma H x) u v := by
  let B := connectionBilinear (gamma H x)
  let D (j k : Fin n) := fderiv ℝ (fun t => H t j k) x
  have hunit : IsUnit (H x) := (hpos x hx).isUnit
  have hmetric : DifferentiableAt ℝ (metricOperator H) x :=
    ((contDiffOn_metricOperator H domain hH).contDiffAt
      (hopen.mem_nhds hx)).differentiableAt (by simp)
  have hentry (j k : Fin n) : DifferentiableAt ℝ (fun t => H t j k) x :=
    (((contDiffOn_pi.mp (contDiffOn_pi.mp hH j) k)).contDiffAt
      (hopen.mem_nhds hx)).differentiableAt (by simp)
  have hHerm : ∀ᶠ y in 𝓝 x, (H y).IsHermitian := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact (hpos y hy).isHermitian
  have hD (j k : Fin n) (w : E n) : D k j w = conj (D j k w) := by
    have he : (fun y => conj (H y j k)) =ᶠ[𝓝 x] (fun y => H y k j) :=
      hHerm.mono fun y hy => hy.apply k j
    change fderiv ℝ (fun y => H y k j) x w =
      conj (fderiv ℝ (fun y => H y j k) x w)
    rw [← he.fderiv_eq (𝕜 := ℝ)]
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] using
      congrArg (fun L : E n →L[ℝ] ℂ => L w)
        (Complex.conjCLE.comp_fderiv (f := fun y => H y j k) (x := x))
  have hcontract (j l k : Fin n) :
      (∑ r, gamma H x r j l * H x r k) = holSlot (D j k) l := by
    rw [holSlot_fderiv_eq_dz]
    exact gamma_contract H x hunit j l k
  have hsym (r j l : Fin n) : gamma H x r j l = gamma H x r l j := by
    unfold gamma
    apply Finset.sum_congr rfl
    intro q _
    rw [dz_coefficient_symm_of_cyclic H x hmetric (hclosed x hx) j l q]
  have hB (a b : E n) : B a b = B b a :=
    connectionBilinear_symm (gamma H x) hsym a b
  have hcompat (a b c : E n) :
      (∑ j, ∑ k, b j * conj (c k) * D j k a) =
        pairing (H x) (B a b) c + pairing (H x) b (B a c) :=
    connectionBilinear_metricCompatible (H x) (hpos x hx).isHermitian
      D hD (gamma H x) hcontract a b c
  have hreal (a b c : E n) :
      fderiv ℝ (fun t => metric H t b c) x a =
        metric H x (B a b) c + metric H x b (B a c) := by
    rw [fderiv_metric_eq_coefficient_sum H x hentry a b c, hcompat]
    simp only [metric, hermitian_eq_pairing, Complex.add_re, mul_add]
  apply eq_of_metric_eq H x hunit
  intro w
  rw [metric_koszul H x hunit hmetric, hreal u v w, hreal v u w, hreal w u v]
  rw [hB v u, hB w u, hB w v,
    metric_symm H x v (B u w) (hpos x hx).isHermitian]
  ring

/-- Complex-linearity in the second connection slot follows for the
actual real Koszul vector, rather than a replacement connection. -/
theorem koszul_complex_smul_right {n : ℕ} (domain : Set (E n)) (H : Coeff n)
    (hopen : IsOpen domain) (hH : ContDiffOn ℝ ∞ H domain)
    (hpos : ∀ x ∈ domain, (H x).PosDef)
    (hclosed : ∀ x ∈ domain, ∀ u v w : E n,
      fderiv ℝ (fun t => omega H t v w) x u -
        fderiv ℝ (fun t => omega H t u w) x v +
        fderiv ℝ (fun t => omega H t u v) x w = 0)
    (x : E n) (hx : x ∈ domain) (u v : E n) (c : ℂ) :
    koszul H x u (c • v) = c • koszul H x u v := by
  rw [koszul_eq_connectionBilinear domain H hopen hH hpos hclosed x hx,
    koszul_eq_connectionBilinear domain H hopen hH hpos hclosed x hx, map_smul]

/-- The exact component formula required by the original classical
finite-coordinate curvature contract. -/
theorem koszul_eq_gamma_sum {n : ℕ} (domain : Set (E n)) (H : Coeff n)
    (hopen : IsOpen domain) (hH : ContDiffOn ℝ ∞ H domain)
    (hpos : ∀ x ∈ domain, (H x).PosDef)
    (hclosed : ∀ x ∈ domain, ∀ u v w : E n,
      fderiv ℝ (fun t => omega H t v w) x u -
        fderiv ℝ (fun t => omega H t u w) x v +
        fderiv ℝ (fun t => omega H t u v) x w = 0)
    (x : E n) (hx : x ∈ domain) (u v : E n) (j : Fin n) :
    koszul H x u v j = ∑ k, ∑ l, gamma H x j k l * v k * u l := by
  rw [koszul_eq_connectionBilinear domain H hopen hH hpos hclosed x hx]
  exact connectionBilinear_apply (gamma H x) u v j

end LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerCoordinateContract
