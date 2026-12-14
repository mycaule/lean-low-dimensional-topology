module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter06.AffineProjectiveContinuation

/-! # Mixed partials in `eq:ab-compatible` -/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.ZeroCurvature

local notation "Plane" => Fin 2 → ℝ
local notation "e₀" => (![(1 : ℝ), 0] : Fin 2 → ℝ)
local notation "e₁" => (![0, (1 : ℝ)] : Fin 2 → ℝ)

section Direction

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def directional (v : Plane) (f : Plane → F) (p : Plane) : F := fderiv ℝ f p v

theorem directional_congr {f g : Plane → F} {p : Plane} (h : f =ᶠ[𝓝 p] g) (v : Plane) :
    directional v f p = directional v g p :=
  congrArg (fun T : Plane →L[ℝ] F => T v) (h.fderiv_eq (𝕜 := ℝ))

theorem directional_smul {f : Plane → F} {c : Plane → ℝ} {p : Plane}
    (hc : DifferentiableAt ℝ c p) (hf : DifferentiableAt ℝ f p) (v : Plane) :
    directional v (fun x => c x • f x) p = c p • directional v f p + directional v c p • f p :=
  congrArg (fun T : Plane →L[ℝ] F => T v) (fderiv_fun_smul hc hf)

theorem directional_add {f g : Plane → F} {p : Plane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (v : Plane) :
    directional v (fun x => f x + g x) p = directional v f p + directional v g p :=
  congrArg (fun T : Plane →L[ℝ] F => T v) (fderiv_fun_add hf hg)

variable [CompleteSpace F]

theorem analyticAt_directional {f : Plane → F} {p : Plane} (hf : AnalyticAt ℝ f p) (v : Plane) :
    AnalyticAt ℝ (directional v f) p :=
  ((ContinuousLinearMap.apply ℝ F v).analyticAt _).comp hf.fderiv

theorem directional_directional {f : Plane → F} {p : Plane} (hf : AnalyticAt ℝ f p)
    (v w : Plane) : directional v (directional w f) p = fderiv ℝ (fderiv ℝ f) p v w := by
  have he : HasFDerivAt (directional w f)
      ((ContinuousLinearMap.apply ℝ F w).comp (fderiv ℝ (fderiv ℝ f) p)) p :=
    (ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp p hf.fderiv.differentiableAt.hasFDerivAt
  exact congrArg (fun T : Plane →L[ℝ] F => T v) he.fderiv

private theorem directional_comm {f : Plane → F} {p : Plane} (hf : AnalyticAt ℝ f p)
    (v w : Plane) : directional v (directional w f) p = directional w (directional v f) p :=
  (directional_directional hf v w).trans
    ((hf.contDiffAt.isSymmSndFDerivAt_of_omega.eq v w).trans (directional_directional hf w v).symm)

end Direction

private theorem mixed_partials {X f g : Plane → Plane} {B : Set Plane} {p : Plane}
    (hB : IsOpen B) (hp : p ∈ B) (hX : AnalyticAt ℝ X p)
    (hf : B.EqOn (directional e₀ X) f) (hg : B.EqOn (directional e₁ X) g) :
    directional e₁ f p = directional e₀ g p := by
  have near {f g : Plane → Plane} (h : B.EqOn f g) : f =ᶠ[𝓝 p] g := by
    filter_upwards [hB.mem_nhds hp] with x hx
    exact h hx
  exact (directional_congr (near hf).symm e₁).trans
    ((directional_comm hX e₁ e₀).trans (directional_congr (near hg) e₀))

private theorem directional_sum_smul {a b : Plane → ℝ} {X Y : Plane → Plane} {p : Plane}
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p) (v : Plane) :
    directional v (fun x => a x • X x + b x • Y x) p =
      (a p • directional v X p + directional v a p • X p) +
      (b p • directional v Y p + directional v b p • Y p) := by
  exact (directional_add (ha.fun_smul hX) (hb.fun_smul hY) v).trans
    (congrArg₂ (· + ·) (directional_smul ha hX v) (directional_smul hb hY v))

private theorem frame_coefficients {X Y : Plane} (hJ : det₂ X Y ≠ 0) {s t u v : ℝ}
    (h : s • X + t • Y = u • X + v • Y) : s = u ∧ t = v := by
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₀ h₁
  constructor
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_right hJ
    unfold det₂
    linear_combination Y 1 * h₀ - Y 0 * h₁
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_right hJ
    unfold det₂
    linear_combination X 0 * h₁ - X 1 * h₀

theorem coefficients_compatible {B : Set Plane} (hB : IsOpen B) {R : Plane → Plane}
    {a b : Plane → ℝ} (hR : AnalyticOnNhd ℝ R B) (ha : AnalyticOnNhd ℝ a B)
    (hb : AnalyticOnNhd ℝ b B) (hPDE : ∀ x ∈ B, ProjectivePDEAt R x (a x) (b x))
    {p : Plane} (hp : p ∈ B) (hJ : jacobian R p ≠ 0) :
    directional e₀ a p = a p ^ 2 ∧ directional e₁ a p = a p * b p ∧
      directional e₀ b p = a p * b p ∧ directional e₁ b p = b p ^ 2 := by
  let X := directional e₀ R
  let Y := directional e₁ R
  have hxx : B.EqOn (directional e₀ X) (fun x => a x • X x + a x • X x) := by
    intro x hx
    calc
      directional e₀ X x = fderiv ℝ (fderiv ℝ R) x e₀ e₀ := directional_directional (hR x hx) _ _
      _ = (2 * a x) • X x := (hPDE x hx).1
      _ = _ := by rw [two_mul, add_smul]
  have hyx : B.EqOn (directional e₀ Y) (fun x => b x • X x + a x • Y x) := by
    intro x hx
    exact (directional_directional (hR x hx) e₀ e₁).trans (hPDE x hx).2.1
  have hxy : B.EqOn (directional e₁ X) (fun x => b x • X x + a x • Y x) := by
    intro x hx
    exact (directional_comm (hR x hx) e₁ e₀).trans (hyx hx)
  have hyy : B.EqOn (directional e₁ Y) (fun x => b x • Y x + b x • Y x) := by
    intro x hx
    calc
      directional e₁ Y x = fderiv ℝ (fderiv ℝ R) x e₁ e₁ := directional_directional (hR x hx) _ _
      _ = (2 * b x) • Y x := (hPDE x hx).2.2
      _ = _ := by rw [two_mul, add_smul]
  have hX := analyticAt_directional (hR p hp) e₀
  have hY := analyticAt_directional (hR p hp) e₁
  have da := (ha p hp).differentiableAt
  have db := (hb p hp).differentiableAt
  have hmixX := mixed_partials hB hp hX hxx hxy
  have hmixY := mixed_partials hB hp hY hyx hyy
  have dx : DifferentiableAt ℝ X p := hX.differentiableAt
  have dy : DifferentiableAt ℝ Y p := hY.differentiableAt
  rw [directional_sum_smul da da dx dx, directional_sum_smul db da dx dy,
    hxy hp, hxx hp, hyx hp] at hmixX
  rw [directional_sum_smul db da dx dy, directional_sum_smul db db dy dy,
    hxy hp, hyy hp, hyx hp] at hmixY
  have cx : (2 * directional e₁ a p + 2 * a p * b p) • X p + (2 * a p ^ 2) • Y p =
      (directional e₀ b p + 3 * a p * b p) • X p + (directional e₀ a p + a p ^ 2) • Y p := by
    funext i
    have h := congrFun hmixX i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h ⊢
    linear_combination h
  have cy : (directional e₁ b p + b p ^ 2) • X p + (directional e₁ a p + 3 * a p * b p) • Y p =
      (2 * b p ^ 2) • X p + (2 * directional e₀ b p + 2 * a p * b p) • Y p := by
    funext i
    have h := congrFun hmixY i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h ⊢
    linear_combination h
  have j : det₂ (X p) (Y p) ≠ 0 := hJ
  obtain ⟨hx₀, hx₁⟩ := frame_coefficients j cx
  obtain ⟨hy₀, hy₁⟩ := frame_coefficients j cy
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -hx₁
  · linear_combination (2 * hx₀ - hy₁) / 3
  · linear_combination (hx₀ - 2 * hy₁) / 3
  · linear_combination hy₀

end LowDimensionalTopology.Geometry.GeodesicRigidity.ZeroCurvature
