module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteKahlerKoszulPullback
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Bilinear and smooth operator packaging of the original Koszul vector

All operators below are finite real-linear packaging of the existing metric
and `sharp`. Their evaluations agree with the original connection; they do
not prescribe a different connection or assume its transformation law.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff ComplexConjugate Matrix Matrix.Norms.Elementwise

namespace LowDimensionalTopology.Unproved.Teichmuller.FiniteKahlerCoordinateContract

local instance {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
    (σ₁₂ := RingHom.id ℝ) (E := E n) (F := ℝ)

local instance {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
    (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n →L[ℝ] ℝ)

local instance {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
    (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n →L[ℝ] E n →L[ℝ] ℝ)

local instance {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
    (σ₁₂ := RingHom.id ℝ) (E := E n) (F := ℝ) (𝕜' := ℝ)

local instance {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
    (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n →L[ℝ] ℝ) (𝕜' := ℝ)

local instance {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
    (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n →L[ℝ] E n →L[ℝ] ℝ) (𝕜' := ℝ)

def sharpOperator {n : ℕ} (H : Coeff n) (x : E n) :
    (E n →L[ℝ] ℝ) →L[ℝ] E n :=
  ({ toFun := fun a => sharp H x a
     map_add' := by
       intro a b
       ext j
       change (∑ m : Fin n,
         ((((a (basis m) + b (basis m) : ℝ) : ℂ) + Complex.I *
           ((a (Complex.I • basis m) + b (Complex.I • basis m) : ℝ) : ℂ)) / 2) *
             (H x)⁻¹ m j) =
         (∑ m : Fin n,
           (((a (basis m) : ℂ) + Complex.I * (a (Complex.I • basis m) : ℂ)) / 2) *
             (H x)⁻¹ m j) +
         ∑ m : Fin n,
           (((b (basis m) : ℂ) + Complex.I * (b (Complex.I • basis m) : ℂ)) / 2) *
             (H x)⁻¹ m j
       rw [← Finset.sum_add_distrib]
       apply Finset.sum_congr rfl
       intro m _
       simp only [Complex.ofReal_add]
       ring
     map_smul' := by
       intro r a
       ext j
       change (∑ m : Fin n,
         ((((r * a (basis m) : ℝ) : ℂ) + Complex.I *
           ((r * a (Complex.I • basis m) : ℝ) : ℂ)) / 2) * (H x)⁻¹ m j) =
         (r : ℂ) * ∑ m : Fin n,
           (((a (basis m) : ℂ) + Complex.I * (a (Complex.I • basis m) : ℂ)) / 2) *
             (H x)⁻¹ m j
       rw [Finset.mul_sum]
       apply Finset.sum_congr rfl
       intro m _
       simp only [Complex.ofReal_mul]
       ring } : (E n →L[ℝ] ℝ) →ₗ[ℝ] E n).toContinuousLinearMap

@[simp] theorem sharpOperator_apply {n : ℕ} (H : Coeff n) (x : E n)
    (a : E n →L[ℝ] ℝ) : sharpOperator H x a = sharp H x a := rfl

def koszulCovectorOperator {n : ℕ} (H : Coeff n) (x : E n) :
    E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ :=
  let D : E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ := fderiv ℝ (metricOperator H) x
  let F : (E n →L[ℝ] E n →L[ℝ] ℝ) →L[ℝ] (E n →L[ℝ] E n →L[ℝ] ℝ) :=
    (ContinuousLinearMap.flipₗᵢ ℝ (E n) (E n) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  (1 / 2 : ℝ) • (D + D.flip - F.comp D.flip : E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ)

theorem koszulCovectorOperator_apply {n : ℕ} (H : Coeff n) (x u v w : E n) :
    koszulCovectorOperator H x u v w =
      (fderiv ℝ (metricOperator H) x u v w +
        fderiv ℝ (metricOperator H) x v u w -
        fderiv ℝ (metricOperator H) x w u v) / 2 := by
  simp only [koszulCovectorOperator, smul_apply,
    add_apply, sub_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearMap.coe_flipₗᵢ, smul_eq_mul]
  ring

def koszulOperator {n : ℕ} (H : Coeff n) (x : E n) :
    E n →L[ℝ] E n →L[ℝ] E n :=
  ((ContinuousLinearMap.compL ℝ (E n) (E n →L[ℝ] ℝ) (E n)) (sharpOperator H x)).comp
    (koszulCovectorOperator H x)

/-- Evaluation recovers exactly the original real Koszul connection. -/
theorem koszulOperator_apply {n : ℕ} (H : Coeff n) (x : E n)
    (hH : DifferentiableAt ℝ (metricOperator H) x) (u v : E n) :
    koszulOperator H x u v = koszul H x u v := by
  change sharp H x (koszulCovectorOperator H x u v) = koszul H x u v
  unfold koszul
  apply congrArg (sharp H x)
  funext w
  rw [koszulCovectorOperator_apply, fderiv_metric H x hH,
    fderiv_metric H x hH, fderiv_metric H x hH]

theorem contDiffOn_inverseEntry {n : ℕ} (H : Coeff n) (s : Set (E n))
    (hH : ContDiffOn ℝ ∞ H s) (hu : ∀ x ∈ s, IsUnit (H x)) (j k : Fin n) :
    ContDiffOn ℝ ∞ (fun x => (H x)⁻¹ j k) s := by
  classical
  have hentry (a b : Fin n) : ContDiffOn ℝ ∞ (fun x => H x a b) s :=
    contDiffOn_pi.mp (contDiffOn_pi.mp hH a) b
  have hdet : ContDiffOn ℝ ∞ (fun x => (H x).det) s := by
    simp_rw [Matrix.det_apply']
    exact ContDiffOn.sum fun σ _ =>
      contDiffOn_const.mul (contDiffOn_prod fun i _ => hentry (σ i) i)
  have hadj : ContDiffOn ℝ ∞ (fun x => (H x).adjugate j k) s := by
    simp_rw [Matrix.adjugate_apply, Matrix.det_apply']
    apply ContDiffOn.sum
    intro σ _
    apply contDiffOn_const.mul
    apply contDiffOn_prod
    intro i _
    by_cases hi : σ i = k
    · simp only [Matrix.updateRow_apply, hi]
      exact contDiffOn_const
    · simp only [Matrix.updateRow_apply, ite_eq_right hi]
      exact hentry (σ i) i
  have hinv : ContDiffOn ℝ ∞ (fun x => (H x).det⁻¹) s :=
    hdet.inv fun x hx => isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det _).mp (hu x hx))
  apply (hinv.mul hadj).congr
  intro x _
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]

theorem contDiffOn_sharpOperator {n : ℕ} (H : Coeff n) (s : Set (E n))
    (hH : ContDiffOn ℝ ∞ H s) (hu : ∀ x ∈ s, IsUnit (H x)) :
    ContDiffOn ℝ ∞ (sharpOperator H) s := by
  classical
  apply contDiffOn_clm_apply.mpr
  intro a
  apply contDiffOn_pi.mpr
  intro j
  change ContDiffOn ℝ ∞ (fun x => ∑ m,
    (((a (basis m) : ℂ) + Complex.I * (a (Complex.I • basis m) : ℂ)) / 2) *
      (H x)⁻¹ m j) s
  exact ContDiffOn.sum fun m _ =>
    contDiffOn_const.mul (contDiffOn_inverseEntry H s hH hu m j)

theorem contDiffOn_koszulOperator {n : ℕ} (H : Coeff n) (s : Set (E n))
    (hs : IsOpen s) (hH : ContDiffOn ℝ ∞ H s) (hu : ∀ x ∈ s, IsUnit (H x)) :
    ContDiffOn ℝ ∞ (koszulOperator H) s := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ (metricOperator H)) s :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hs).mp (contDiffOn_metricOperator H s hH)).2
  have hf : ContDiffOn ℝ ∞ (fun x => (fderiv ℝ (metricOperator H) x).flip) s :=
    (ContinuousLinearMap.flipₗᵢ ℝ (E n) (E n) (E n →L[ℝ] ℝ)).contDiff.comp_contDiffOn hD
  have hc : ContDiffOn ℝ ∞ (koszulCovectorOperator H) s := by
    exact (hD.add hf |>.sub
      (contDiffOn_const.clm_comp hf)).const_smul (1 / 2 : ℝ)
  exact ((ContinuousLinearMap.compL ℝ (E n) (E n →L[ℝ] ℝ) (E n)).contDiff.comp_contDiffOn
    (contDiffOn_sharpOperator H s hH hu)).clm_comp hc

end LowDimensionalTopology.Unproved.Teichmuller.FiniteKahlerCoordinateContract
