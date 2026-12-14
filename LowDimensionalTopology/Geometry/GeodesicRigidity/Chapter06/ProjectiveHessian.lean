module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! # The four directions in `lem:FH-zero-curvature` -/

@[expose] public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.ZeroCurvature

local notation "Plane" => Fin 2 → ℝ
local notation "e₀" => (![(1 : ℝ), 0] : Fin 2 → ℝ)
local notation "e₁" => (![0, (1 : ℝ)] : Fin 2 → ℝ)

def det₂ (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

def jacobian (R : Plane → Plane) (p : Plane) : ℝ :=
  det₂ (fderiv ℝ R p e₀) (fderiv ℝ R p e₁)

def ProjectivePDEAt (R : Plane → Plane) (p : Plane) (a b : ℝ) : Prop :=
  let L := fderiv ℝ R p
  let H := fderiv ℝ (fderiv ℝ R) p
  H e₀ e₀ = (2 * a) • L e₀ ∧ H e₀ e₁ = b • L e₀ + a • L e₁ ∧ H e₁ e₁ = (2 * b) • L e₁

private theorem cramer {X Y : Plane} (h : det₂ X Y ≠ 0) (z : Plane) :
    z = (det₂ z Y / det₂ X Y) • X + (det₂ X z / det₂ X Y) • Y := by
  funext i
  change z i = det₂ z Y / det₂ X Y * X i + det₂ X z / det₂ X Y * Y i
  field_simp [h]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl <;> unfold det₂ <;> ring

theorem projectivePDEAt_of_zero_curvature {R : Plane → Plane} {p : Plane}
    (hR : AnalyticAt ℝ R p) (hJ : jacobian R p ≠ 0)
    (hcurv : ∀ v, det₂ (fderiv ℝ R p v) (fderiv ℝ (fderiv ℝ R) p v v) = 0) :
    let W := fderiv ℝ (fderiv ℝ R) p e₀ e₁
    ProjectivePDEAt R p (det₂ (fderiv ℝ R p e₀) W / jacobian R p)
      (det₂ W (fderiv ℝ R p e₁) / jacobian R p) := by
  let L := fderiv ℝ R p
  let H := fderiv ℝ (fderiv ℝ R) p
  let X := L e₀
  let Y := L e₁
  let U := H e₀ e₀
  let W := H e₀ e₁
  let V := H e₁ e₁
  have hj : det₂ X Y ≠ 0 := hJ
  have hsym : H e₁ e₀ = H e₀ e₁ := hR.contDiffAt.isSymmSndFDerivAt_of_omega.eq _ _
  have hxx : det₂ X U = 0 := hcurv e₀
  have hyy : det₂ Y V = 0 := hcurv e₁
  have hplus : det₂ (X + Y) ((U + W) + (W + V)) = 0 := by
    have h : det₂ (L (e₀ + e₁)) (H (e₀ + e₁) (e₀ + e₁)) = 0 := hcurv _
    rw [L.map_add, H.map_add] at h
    change det₂ (X + Y) (H e₀ (e₀ + e₁) + H e₁ (e₀ + e₁)) = 0 at h
    rwa [(H e₀).map_add, (H e₁).map_add, hsym] at h
  have hminus : det₂ (X - Y) ((U - W) - (W - V)) = 0 := by
    have h : det₂ (L (e₀ - e₁)) (H (e₀ - e₁) (e₀ - e₁)) = 0 := hcurv _
    rw [L.map_sub, H.map_sub] at h
    change det₂ (X - Y) (H e₀ (e₀ - e₁) - H e₁ (e₀ - e₁)) = 0 at h
    rwa [(H e₀).map_sub, (H e₁).map_sub, hsym] at h
  have hcoeff : det₂ U Y = 2 * det₂ X W ∧ det₂ X V = 2 * det₂ W Y := by
    simp only [det₂, Pi.add_apply] at hplus
    simp only [det₂, Pi.sub_apply] at hminus
    unfold det₂ at hxx hyy ⊢
    constructor
    · linear_combination (hminus - hplus) / 2 + hyy
    · linear_combination (hplus + hminus) / 2 - hxx
  have hvy : det₂ V Y = 0 := by
    unfold det₂ at hyy ⊢
    linear_combination -hyy
  change U = (2 * (det₂ X W / det₂ X Y)) • X ∧
    W = (det₂ W Y / det₂ X Y) • X + (det₂ X W / det₂ X Y) • Y ∧
    V = (2 * (det₂ W Y / det₂ X Y)) • Y
  refine ⟨(cramer hj U).trans ?_, cramer hj W, (cramer hj V).trans ?_⟩
  · rw [hcoeff.1, hxx, zero_div, zero_smul, add_zero, mul_div_assoc]
  · rw [hvy, hcoeff.2, zero_div, zero_smul, zero_add, mul_div_assoc]

private theorem analyticAt_eval_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Plane → Plane →L[ℝ] F} {x : Plane} (hA : AnalyticAt ℝ A x) (v : Plane) :
    AnalyticAt ℝ (fun y => A y v) x :=
  ((ContinuousLinearMap.apply ℝ F v).analyticAt _).comp hA

private theorem analyticAt_det₂ {f g : Plane → Plane} {x : Plane}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => det₂ (f y) (g y)) x := by
  have coord {u : Plane → Plane} (hu : AnalyticAt ℝ u x) (i : Fin 2) :
      AnalyticAt ℝ (fun y => u y i) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).analyticAt _).comp hu
  exact ((coord hf 0).mul (coord hg 1)).sub ((coord hf 1).mul (coord hg 0))

theorem exists_regular_ball_projectivePDE {R : Plane → Plane} {V U : Set Plane}
    (hR : AnalyticOnNhd ℝ R V) (hV : IsPreconnected V) (hU : IsOpen U)
    (hUV : U ⊆ V) (hne : U.Nonempty) (hrank : ∃ x ∈ V, jacobian R x ≠ 0)
    (hcurv : ∀ x ∈ U, ∀ v, det₂ (fderiv ℝ R x v) (fderiv ℝ (fderiv ℝ R) x v v) = 0) :
    ∃ p ∈ U, ∃ r > 0, ball p r ⊆ U ∧ (∀ x ∈ ball p r, jacobian R x ≠ 0) ∧
      ∃ a b : Plane → ℝ, AnalyticOnNhd ℝ a (ball p r) ∧ AnalyticOnNhd ℝ b (ball p r) ∧
        ∀ x ∈ ball p r, ProjectivePDEAt R x (a x) (b x) := by
  let X (y : Plane) := fderiv ℝ R y e₀
  let Y (y : Plane) := fderiv ℝ R y e₁
  let W (y : Plane) := fderiv ℝ (fderiv ℝ R) y e₀ e₁
  have hX : AnalyticOnNhd ℝ X V := fun x hx => analyticAt_eval_const (hR x hx).fderiv e₀
  have hY : AnalyticOnNhd ℝ Y V := fun x hx => analyticAt_eval_const (hR x hx).fderiv e₁
  have hW : AnalyticOnNhd ℝ W V := fun x hx =>
    analyticAt_eval_const (analyticAt_eval_const (hR x hx).fderiv.fderiv e₀) e₁
  have hJ : AnalyticOnNhd ℝ (jacobian R) V := fun x hx => analyticAt_det₂ (hX x hx) (hY x hx)
  obtain ⟨p, hpU, hpJ⟩ : ∃ p ∈ U, jacobian R p ≠ 0 := by
    by_contra hall
    obtain ⟨u, hu⟩ := hne
    have hz : jacobian R =ᶠ[𝓝 u] 0 := by
      filter_upwards [hU.mem_nhds hu] with z hz
      change jacobian R z = 0
      by_contra h
      exact hall ⟨z, hz, h⟩
    obtain ⟨q, hq, hqJ⟩ := hrank
    exact hqJ (hJ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hV (hUV hu) hz hq)
  have hnb : U ∩ {x | jacobian R x ≠ 0} ∈ 𝓝 p :=
    inter_mem (hU.mem_nhds hpU) ((hJ p (hUV hpU)).continuousAt.eventually_ne hpJ)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnb
  refine ⟨p, hpU, r, hr, fun x hx => (hball hx).1, fun x hx => (hball hx).2,
    fun x => det₂ (X x) (W x) / jacobian R x, fun x => det₂ (W x) (Y x) / jacobian R x,
    ?_, ?_, ?_⟩
  · intro x hx
    have h := hUV (hball hx).1
    exact (analyticAt_det₂ (hX x h) (hW x h)).div (hJ x h) (hball hx).2
  · intro x hx
    have h := hUV (hball hx).1
    exact (analyticAt_det₂ (hW x h) (hY x h)).div (hJ x h) (hball hx).2
  · intro x hx
    exact projectivePDEAt_of_zero_curvature (hR x (hUV (hball hx).1)) (hball hx).2
      (hcurv x (hball hx).1)

end LowDimensionalTopology.Geometry.GeodesicRigidity.ZeroCurvature
