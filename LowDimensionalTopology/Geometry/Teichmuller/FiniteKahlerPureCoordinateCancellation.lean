module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerChristoffelComparison
public import LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerKoszulOperator

/-!
# Pure holomorphic cancellation for the original finite Christoffel array

The inverse-matrix contraction is differentiated on the actual open domain.
Commuting the two real Hessian directions proves the holomorphic derivative
commutation, and the original invertible coefficient matrix cancels the
remaining contracted expression.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Topology Matrix
open scoped ContDiff ComplexConjugate Matrix.Norms.Elementwise

namespace LowDimensionalTopology.Unproved.Teichmuller.FiniteKahlerCoordinateContract

theorem dz_mul {n : ℕ} (f₁ f₂ : E n → ℂ) (r : Fin n) (x : E n)
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) :
    dz (fun y => f₁ y * f₂ y) r x = dz f₁ r x * f₂ x + f₁ x * dz f₂ r x := by
  simp only [dz, fderiv_fun_mul h₁ h₂, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

theorem dz_sum {n : ℕ} (f : Fin n → E n → ℂ) (r : Fin n) (x : E n)
    (hf : ∀ j, DifferentiableAt ℝ (f j) x) :
    dz (fun y => ∑ j, f j y) r x = ∑ j, dz (f j) r x := by
  classical
  unfold dz
  simp only [fderiv_fun_sum (fun j _ => hf j), _root_.sum_apply]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]

theorem dz_congr_of_eventuallyEq {n : ℕ} {f g : E n → ℂ} {x : E n}
    (h : f =ᶠ[𝓝 x] g) (r : Fin n) : dz f r x = dz g r x := by
  unfold dz
  rw [h.fderiv_eq (𝕜 := ℝ)]

theorem dz_comm {n : ℕ} (f : E n → ℂ) (x : E n)
    (hf : ContDiffAt ℝ 2 f x) (r l : Fin n) :
    dz (fun y => dz f l y) r x = dz (fun y => dz f r y) l x := by
  let DD := fderiv ℝ (fderiv ℝ f) x
  have hsym : ∀ u v : E n, DD u v = DD v u :=
    hf.isSymmSndFDerivAt (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have heval (b : E n) : HasFDerivAt (fun y => fderiv ℝ f y b) (DD.flip b) x := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      hD.hasFDerivAt.clm_apply (hasFDerivAt_const b x)
  have hdz (b : Fin n) (u : E n) :
      fderiv ℝ (fun y => dz f b y) x u =
        (DD u (basis b) - Complex.I * DD u (Complex.I • basis b)) / 2 := by
    have hh := ((heval (basis b)).sub
      ((heval (Complex.I • basis b)).const_mul Complex.I)).mul_const (2 : ℂ)⁻¹
    simpa only [dz, div_eq_mul_inv, _root_.smul_apply, _root_.sub_apply,
      Pi.sub_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, mul_comm] using
      congrArg (fun L : E n →L[ℝ] ℂ => L u) hh.fderiv
  change (fderiv ℝ (fun y => dz f l y) x (basis r) -
      Complex.I * fderiv ℝ (fun y => dz f l y) x (Complex.I • basis r)) / 2 =
    (fderiv ℝ (fun y => dz f r y) x (basis l) -
      Complex.I * fderiv ℝ (fun y => dz f r y) x (Complex.I • basis l)) / 2
  rw [hdz l (basis r), hdz l (Complex.I • basis r),
    hdz r (basis l), hdz r (Complex.I • basis l)]
  rw [hsym (basis r) (basis l), hsym (basis r) (Complex.I • basis l),
    hsym (Complex.I • basis r) (basis l),
    hsym (Complex.I • basis r) (Complex.I • basis l)]
  ring

theorem contDiffOn_dz {n : ℕ} (f : E n → ℂ) (domain : Set (E n))
    (hopen : IsOpen domain) (hf : ContDiffOn ℝ ∞ f domain) (l : Fin n) :
    ContDiffOn ℝ ∞ (fun x => dz f l x) domain := by
  have hD := ((contDiffOn_infty_iff_fderiv_of_isOpen hopen).mp hf).2
  have h₁ : ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x (basis l)) domain :=
    hD.clm_apply contDiffOn_const
  have hI : ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x (Complex.I • basis l)) domain :=
    hD.clm_apply contDiffOn_const
  exact (h₁.sub ((contDiffOn_const (c := Complex.I)).mul hI)).div_const (2 : ℂ)

theorem contDiffOn_gamma {n : ℕ} (H : Coeff n) (domain : Set (E n))
    (hopen : IsOpen domain) (hH : ContDiffOn ℝ ∞ H domain)
    (hu : ∀ x ∈ domain, IsUnit (H x)) (j k l : Fin n) :
    ContDiffOn ℝ ∞ (fun x => gamma H x j k l) domain := by
  classical
  change ContDiffOn ℝ ∞
    (fun x => ∑ m, (H x)⁻¹ m j * dz (fun y => H y k m) l x) domain
  apply ContDiffOn.sum
  intro m _
  exact (contDiffOn_inverseEntry H domain hH hu m j).mul
    (contDiffOn_dz (fun y => H y k m) domain hopen
      (contDiffOn_pi.mp (contDiffOn_pi.mp hH k) m) l)

/-- The exact raised holomorphic array has zero pure holomorphic curvature.
The proof uses only smoothness and local invertibility of the same H. -/
theorem gamma_pureHolomorphic {n : ℕ} (domain : Set (E n)) (H : Coeff n)
    (hopen : IsOpen domain) (hH : ContDiffOn ℝ ∞ H domain)
    (hu : ∀ x ∈ domain, IsUnit (H x)) (x : E n) (hx : x ∈ domain)
    (j k l r : Fin n) :
    dz (fun y => gamma H y j k l) r x - dz (fun y => gamma H y j k r) l x +
      (∑ a, gamma H x j a r * gamma H x a k l) -
      (∑ a, gamma H x j a l * gamma H x a k r) = 0 := by
  classical
  have hentry (b c : Fin n) : ContDiffAt ℝ 2 (fun y => H y b c) x :=
    ((contDiffOn_pi.mp (contDiffOn_pi.mp hH b) c).contDiffAt
      (hopen.mem_nhds hx)).of_le (by simp)
  have hdH (b c : Fin n) : DifferentiableAt ℝ (fun y => H y b c) x :=
    (hentry b c).differentiableAt (by simp)
  have hdG (a b c : Fin n) : DifferentiableAt ℝ (fun y => gamma H y a b c) x :=
    ((contDiffOn_gamma H domain hopen hH hu a b c).contDiffAt
      (hopen.mem_nhds hx)).differentiableAt (by simp)
  have hder (b c q : Fin n) :
      (∑ a, (dz (fun y => gamma H y a k c) b x * H x a q +
        gamma H x a k c * dz (fun y => H y a q) b x)) =
      dz (fun y => dz (fun z => H z k q) c y) b x := by
    have hfun : (fun y => ∑ a, gamma H y a k c * H y a q) =ᶠ[𝓝 x]
        (fun y => dz (fun z => H z k q) c y) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact gamma_contract H y (hu y hy) k c q
    calc
      _ = dz (fun y => ∑ a, gamma H y a k c * H y a q) b x := by
        rw [dz_sum (fun a y => gamma H y a k c * H y a q) b x
          (fun a => (hdG a k c).mul (hdH a q))]
        apply Finset.sum_congr rfl
        intro a _
        exact (dz_mul _ _ b x (hdG a k c) (hdH a q)).symm
      _ = _ := dz_congr_of_eventuallyEq hfun b
  let C : Fin n → ℂ := fun i =>
    dz (fun y => gamma H y i k l) r x - dz (fun y => gamma H y i k r) l x +
      (∑ a, gamma H x i a r * gamma H x a k l) -
      (∑ a, gamma H x i a l * gamma H x a k r)
  have hzero (q : Fin n) : (∑ i, C i * H x i q) = 0 := by
    have hquad (b c : Fin n) :
        (∑ i, (∑ a, gamma H x i a b * gamma H x a k c) * H x i q) =
        ∑ a, gamma H x a k c * dz (fun y => H y a q) b x := by
      calc
        _ = ∑ a, gamma H x a k c * (∑ i, gamma H x i a b * H x i q) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by simp_rw [gamma_contract H x (hu x hx)]
    calc
      _ = (∑ i, (dz (fun y => gamma H y i k l) r x * H x i q +
            gamma H x i k l * dz (fun y => H y i q) r x)) -
          (∑ i, (dz (fun y => gamma H y i k r) l x * H x i q +
            gamma H x i k r * dz (fun y => H y i q) l x)) := by
        dsimp only [C]
        simp only [sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [hquad r l, hquad l r]
        ring
      _ = dz (fun y => dz (fun z => H z k q) l y) r x -
          dz (fun y => dz (fun z => H z k q) r y) l x := by
        rw [hder r l q, hder l r q]
      _ = 0 := sub_eq_zero.mpr (dz_comm _ x (hentry k q) r l)
  have hz : C ᵥ* H x = 0 := by
    funext q
    exact hzero q
  have hC : C = 0 := by
    calc
      C = (C ᵥ* H x) ᵥ* (H x)⁻¹ := by
        rw [Matrix.vecMul_vecMul,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hu x hx)),
          Matrix.vecMul_one]
      _ = 0 := by rw [hz]; simp
  exact congrArg (fun a : Fin n → ℂ => a j) hC

end LowDimensionalTopology.Unproved.Teichmuller.FiniteKahlerCoordinateContract
