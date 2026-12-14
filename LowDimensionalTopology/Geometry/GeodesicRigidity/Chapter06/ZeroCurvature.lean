module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter06.ProjectivePDECompatibility
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # An affine denominator and the projective map in `lem:FH-zero-curvature` -/

@[expose] public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.ZeroCurvature

local notation "Plane" => Fin 2 → ℝ
local notation "e₀" => (![(1 : ℝ), 0] : Fin 2 → ℝ)
local notation "e₁" => (![0, (1 : ℝ)] : Fin 2 → ℝ)

private def axis : Fin 2 → Plane := ![e₀, e₁]

private def coeff (a b : Plane → ℝ) : Fin 2 → Plane → ℝ := ![a, b]

private theorem zero_of_axes {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : Plane →L[ℝ] F) (h : ∀ i, A (axis i) = 0) : A = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = v 0 • axis 0 + v 1 • axis 1 := by
    funext i
    fin_cases i
    · change v 0 = v 0 * 1 + v 1 * 0
      ring
    · change v 1 = v 0 * 0 + v 1 * 1
      ring
  change A v = 0
  calc
    A v = A (v 0 • axis 0 + v 1 • axis 1) := congrArg A hv
    _ = 0 := by rw [A.map_add, A.map_smul, A.map_smul, h 0, h 1]; simp

private theorem bilinear_zero_of_axes {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : Plane →L[ℝ] Plane →L[ℝ] F) (h : ∀ i j, H (axis i) (axis j) = 0) : H = 0 :=
  zero_of_axes H (fun i => zero_of_axes (H (axis i)) (h i))

private theorem directional_mul {f g : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (v : Plane) :
    directional v (fun x => f x * g x) p = f p * directional v g p + g p * directional v f p :=
  congrArg (fun T : Plane →L[ℝ] ℝ => T v) (fderiv_fun_mul hf hg)

private theorem directional_neg {f : Plane → ℝ} {p : Plane} (v : Plane) :
    directional v (fun x => -f x) p = -directional v f p :=
  congrArg (fun T : Plane →L[ℝ] ℝ => T v) (fderiv_fun_neg (𝕜 := ℝ) (f := f) (x := p))

private theorem directional_inv {f : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f p) (hne : f p ≠ 0) (v : Plane) :
    directional v (fun x => (f x)⁻¹) p = (-(f p ^ 2)⁻¹) * directional v f p :=
  congrArg (fun T : Plane →L[ℝ] ℝ => T v)
    ((hasDerivAt_inv hne).comp_hasFDerivAt p hf.hasFDerivAt).fderiv

private theorem local_reciprocal {B : Set Plane} {A : Fin 2 → Plane → ℝ}
    (hB : IsOpen B) (hne : B.Nonempty) (hA : ∀ i, AnalyticOnNhd ℝ (A i) B)
    (hgrad : ∀ i j x, x ∈ B → directional (axis i) (A j) x = A j x * A i x) :
    ∃ p ∈ B, ∃ r > 0, ball p r ⊆ B ∧ ∃ den : Plane → ℝ,
      AnalyticOnNhd ℝ den (ball p r) ∧ den p ≠ 0 ∧
        ∀ i x, x ∈ ball p r → directional (axis i) den x = -(den x * A i x) := by
  by_cases h : ∃ p ∈ B, ∃ k : Fin 2, A k p ≠ 0
  · obtain ⟨p, hp, k, hk⟩ := h
    have hnb : B ∩ {x | A k x ≠ 0} ∈ 𝓝 p :=
      inter_mem (hB.mem_nhds hp) ((hA k p hp).continuousAt.eventually_ne hk)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnb
    refine ⟨p, hp, r, hr, fun x hx => (hball hx).1, fun x => (A k x)⁻¹,
      fun x hx => (hA k x (hball hx).1).inv (hball hx).2, inv_ne_zero hk, ?_⟩
    intro i x hx
    have hn : A k x ≠ 0 := (hball hx).2
    rw [directional_inv (hA k x (hball hx).1).differentiableAt hn, hgrad i k x (hball hx).1]
    field_simp [hn]
  · obtain ⟨p, hp⟩ := hne
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds hp)
    refine ⟨p, hp, r, hr, hball, fun _ => 1, fun _ _ => analyticAt_const, one_ne_zero, ?_⟩
    intro i x hx
    have hz : A i x = 0 := by
      by_contra hn
      exact h ⟨x, hball hx, i, hn⟩
    simp [directional, hz]

theorem exists_common_denominator {R : Plane → Plane} {a b : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hne : B.Nonempty) (hR : AnalyticOnNhd ℝ R B)
    (ha : AnalyticOnNhd ℝ a B) (hb : AnalyticOnNhd ℝ b B)
    (hJ : ∀ x ∈ B, jacobian R x ≠ 0) (hPDE : ∀ x ∈ B, ProjectivePDEAt R x (a x) (b x)) :
    ∃ p ∈ B, ∃ r > 0, ball p r ⊆ B ∧ ∃ den : Plane → ℝ,
      AnalyticOnNhd ℝ den (ball p r) ∧ den p ≠ 0 ∧
      (ball p r).EqOn (fderiv ℝ (fderiv ℝ den)) 0 ∧
      (ball p r).EqOn (fderiv ℝ (fderiv ℝ (fun x => den x • R x))) 0 := by
  let A := coeff a b
  have hA (i : Fin 2) : AnalyticOnNhd ℝ (A i) B := by
    fin_cases i
    · exact ha
    · exact hb
  have hgrad (i j : Fin 2) (x : Plane) (hx : x ∈ B) :
      directional (axis i) (A j) x = A j x * A i x := by
    obtain ⟨h00, h10, h01, h11⟩ := coefficients_compatible hB hR ha hb hPDE hx (hJ x hx)
    fin_cases i <;> fin_cases j
    · exact h00.trans (pow_two _)
    · exact h01.trans (mul_comm _ _)
    · exact h10
    · exact h11.trans (pow_two _)
  have hR₂ (i j : Fin 2) (x : Plane) (hx : x ∈ B) :
      directional (axis i) (directional (axis j) R) x =
        A j x • directional (axis i) R x + A i x • directional (axis j) R x := by
    rw [directional_directional (hR x hx)]
    obtain ⟨h00, h01, h11⟩ := hPDE x hx
    rw [two_mul, add_smul] at h00 h11
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact ((hR x hx).contDiffAt.isSymmSndFDerivAt_of_omega.eq e₁ e₀).trans
        (h01.trans (add_comm _ _))
    · exact h11
  obtain ⟨p, hp, r, hr, hCB, den, hden, hpos, hd⟩ := local_reciprocal hB hne hA hgrad
  let C := ball p r
  have hC : IsOpen C := Metric.isOpen_ball
  have hRC : AnalyticOnNhd ℝ R C := hR.mono hCB
  have hnum : AnalyticOnNhd ℝ (fun x => den x • R x) C := hden.smul hRC
  have hzDen : C.EqOn (fderiv ℝ (fderiv ℝ den)) 0 := by
    intro q hq
    apply bilinear_zero_of_axes
    intro i j
    rw [← directional_directional (hden q hq)]
    have he : directional (axis j) den =ᶠ[𝓝 q] fun x => -(den x * A j x) := by
      filter_upwards [hC.mem_nhds hq] with x hx
      exact hd j x hx
    rw [directional_congr he, directional_neg, directional_mul (hden q hq).differentiableAt
      (hA j q (hCB hq)).differentiableAt, hgrad i j q (hCB hq), hd i q hq]
    ring
  refine ⟨p, hp, r, hr, hCB, den, hden, hpos, hzDen, ?_⟩
  intro q hq
  apply bilinear_zero_of_axes
  intro i j
  rw [← directional_directional (hnum q hq)]
  have he : directional (axis j) (fun x => den x • R x) =ᶠ[𝓝 q]
      fun x => den x • directional (axis j) R x + directional (axis j) den x • R x := by
    filter_upwards [hC.mem_nhds hq] with x hx
    exact directional_smul (hden x hx).differentiableAt (hRC x hx).differentiableAt (axis j)
  have dd : directional (axis i) (directional (axis j) den) q = 0 := by
    rw [directional_directional (hden q hq), hzDen hq]; rfl
  have dden := (hden q hq).differentiableAt
  have dR := (hRC q hq).differentiableAt
  have dden' := (analyticAt_directional (hden q hq) (axis j)).differentiableAt
  have dR' := (analyticAt_directional (hRC q hq) (axis j)).differentiableAt
  rw [directional_congr he, directional_add (dden.fun_smul dR') (dden'.fun_smul dR) (axis i),
    directional_smul dden dR', directional_smul dden' dR, hR₂ i j q (hCB hq), dd, zero_smul,
    add_zero, hd i q hq, hd j q hq]
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  ring

theorem exists_projective_matrix_of_zero_curvature {R : Plane → Plane} {V U : Set Plane}
    (hR : AnalyticOnNhd ℝ R V) (hV : IsPreconnected V) (hU : IsOpen U)
    (hUV : U ⊆ V) (hne : U.Nonempty) (hrank : ∃ x ∈ V, jacobian R x ≠ 0)
    (hcurv : ∀ x ∈ U, ∀ v, det₂ (fderiv ℝ R x v) (fderiv ℝ (fderiv ℝ R) x v v) = 0) :
    ∃ M : Matrix.GeneralLinearGroup (Fin 3) ℝ, ∀ x ∈ V, ∃ t : ℝ, t ≠ 0 ∧
      (M : Matrix (Fin 3) (Fin 3) ℝ).mulVec (affineLift x) = t • affineLift (R x) := by
  obtain ⟨p, -, r, hr, hBU, hJ, a, b, ha, hb, hPDE⟩ :=
    exists_regular_ball_projectivePDE hR hV hU hUV hne hrank hcurv
  have hBV := hBU.trans hUV
  obtain ⟨q, hq, s, hs, hCB, den, hden, hpos, hHden, hHnum⟩ :=
    exists_common_denominator Metric.isOpen_ball ⟨p, Metric.mem_ball_self hr⟩
      (hR.mono hBV) ha hb hJ hPDE
  exact exists_projective_matrix_of_zero_hessians hR hV Metric.isOpen_ball
    (convex_ball q s).isPreconnected (hCB.trans hBV) (Metric.mem_ball_self hs) (hJ q hq) hpos
    hden.contDiffOn_of_completeSpace hHden hHnum

end LowDimensionalTopology.Geometry.GeodesicRigidity.ZeroCurvature
