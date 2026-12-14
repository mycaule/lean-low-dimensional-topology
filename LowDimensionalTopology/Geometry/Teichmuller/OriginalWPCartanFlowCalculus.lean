module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalWPCartanCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Differentiating a two-form pullback at the identity

Joint smoothness and the actual time velocity near the base point determine
the derivative of the spatial differential. The resulting formula concerns
the literal pullback curve of whole continuous alternating maps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.OriginalWPCartanCalculus

variable {n : ℕ}
local notation "E" => Fin n → ℂ

private theorem spatialDerivative_eq_joint
    {Ψ : ℝ → E → E} {t : ℝ} {x : E}
    (h : DifferentiableAt ℝ (Function.uncurry Ψ) (t,x)) (a : E) :
    fderiv ℝ (Ψ t) x a = fderiv ℝ (Function.uncurry Ψ) (t,x) (0,a) := by
  have H := h.hasFDerivAt.comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
  simpa [Function.comp_def, Function.uncurry_def] using
    congrArg (fun L : E →L[ℝ] E => L a) H.fderiv

private theorem timeDerivative_eq_joint
    {Ψ : ℝ → E → E} {t : ℝ} {x : E}
    (h : DifferentiableAt ℝ (Function.uncurry Ψ) (t,x)) :
    deriv (fun s => Ψ s x) t = fderiv ℝ (Function.uncurry Ψ) (t,x) (1,0) := by
  have H := h.hasFDerivAt.comp t
    ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const x t))
  simpa [Function.comp_def, Function.uncurry_def] using H.hasDerivAt.deriv

/-- The mixed derivative at time zero is the spatial derivative of the
actual initial velocity. -/
theorem hasDerivAt_spatialDerivative_of_initialVelocity
    {Ψ : ℝ → E → E} {W : E → E} {x : E}
    (hΨ : ContDiffAt ℝ ∞ (Function.uncurry Ψ) (0,x))
    (hgen : ∀ᶠ y in 𝓝 x, HasDerivAt (fun t => Ψ t y) (W y) 0) (a : E) :
    HasDerivAt (fun t => fderiv ℝ (Ψ t) x a) (fderiv ℝ W x a) 0 := by
  let F : ℝ × E → E := Function.uncurry Ψ
  let D₂ := fderiv ℝ (fderiv ℝ F) (0,x)
  have hDF : DifferentiableAt ℝ (fderiv ℝ F) (0,x) :=
    (hΨ.fderiv_right (m := 1) (by simp)).differentiableAt_one
  have hnear : ∀ᶠ z in 𝓝 (0,x), DifferentiableAt ℝ F z := by
    filter_upwards [(hΨ.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)]
      with z hz using hz.differentiableAt (by norm_num)
  have hleft : HasDerivAt (fun t => fderiv ℝ F (t,x) (0,a))
      (D₂ (1,0) (0,a)) 0 := by
    have H := (hDF.hasFDerivAt.comp (0 : ℝ)
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).prodMk
        (hasFDerivAt_const x (0 : ℝ)))).clm_apply
      (hasFDerivAt_const (0,a) (0 : ℝ))
    simpa [D₂] using H.hasDerivAt
  have hright := (hDF.hasFDerivAt.comp x
    ((hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))).clm_apply
      (hasFDerivAt_const ((1 : ℝ), (0 : E)) x)
  have hrightEq : W =ᶠ[𝓝 x] (fun y => fderiv ℝ F (0,y) (1,0)) := by
    have hn : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F (0,y) :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually hnear
    filter_upwards [hgen, hn] with y hy hFy
    exact hy.deriv.symm.trans (timeDerivative_eq_joint hFy)
  have hW : fderiv ℝ W x a = D₂ (0,a) (1,0) := by
    simpa [D₂] using congrArg (fun L : E →L[ℝ] E => L a)
      (hright.congr_of_eventuallyEq hrightEq).fderiv
  have hsym : D₂ (1,0) (0,a) = D₂ (0,a) (1,0) :=
    hΨ.isSymmSndFDerivAt (by simp) (1,0) (0,a)
  rw [← hW] at hsym
  apply (hleft.congr_deriv hsym).congr_of_eventuallyEq
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ F (t,x) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually hnear
  filter_upwards [hn] with t ht
  exact spatialDerivative_eq_joint ht a

private theorem deriv_twoForm_apply
    {A : ℝ → E [⋀^Fin 2]→L[ℝ] ℝ} {u v : ℝ → E}
    {A' : E [⋀^Fin 2]→L[ℝ] ℝ} {u' v' : E}
    (hA : HasDerivAt A A' 0) (hu : HasDerivAt u u' 0) (hv : HasDerivAt v v' 0) :
    deriv (fun t => A t ![u t,v t]) 0 =
      A' ![u 0,v 0] + A 0 ![u',v 0] + A 0 ![u 0,v'] := by
  let v₂ : Fin 2 → ℝ → E := ![u,v]
  have hd (i : Fin 2) : DifferentiableAt ℝ (v₂ i) 0 := by
    fin_cases i
    · exact hu.differentiableAt
    · exact hv.differentiableAt
  have h0 : Function.update (fun i => v₂ i 0) 0 (fderiv ℝ (v₂ 0) 0 1) = ![u',v 0] := by
    funext i
    fin_cases i <;> simp [v₂, hu.deriv]
  have h1 : Function.update (fun i => v₂ i 0) 1 (fderiv ℝ (v₂ 1) 0 1) = ![u 0,v'] := by
    funext i
    fin_cases i <;> simp [v₂, hv.deriv]
  have hvec (t : ℝ) : (fun i => v₂ i t) = ![u t,v t] := by
    funext i
    fin_cases i <;> rfl
  have h := fderiv_continuousAlternatingMap_apply_apply hA.differentiableAt hd (1 : ℝ)
  rw [Fin.sum_univ_two, h0, h1] at h
  simpa only [hvec, fderiv_apply_one_eq_deriv, hA.deriv, add_assoc] using h

/-- The derivative of the actual whole pullback curve at the identity,
evaluated on two fixed vectors. -/
theorem deriv_pullback_twoForm_apply
    {Ω : E → E [⋀^Fin 2]→L[ℝ] ℝ} {Ψ : ℝ → E → E} {W : E → E} {x : E}
    (hΨ : ContDiffAt ℝ ∞ (Function.uncurry Ψ) (0,x))
    (hΩ : DifferentiableAt ℝ Ω x)
    (hzero : (fun y => Ψ 0 y) =ᶠ[𝓝 x] id)
    (hgen : ∀ᶠ y in 𝓝 x, HasDerivAt (fun t => Ψ t y) (W y) 0) (a b : E) :
    (deriv (fun t => (Ω (Ψ t x)).compContinuousLinearMap (fderiv ℝ (Ψ t) x)) 0) ![a,b] =
      (fderiv ℝ Ω x (W x)) ![a,b] +
        Ω x ![fderiv ℝ W x a,b] + Ω x ![a,fderiv ℝ W x b] := by
  have hx : Ψ 0 x = x := hzero.self_of_nhds
  have hDx : fderiv ℝ (Ψ 0) x = ContinuousLinearMap.id ℝ E := by
    rw [hzero.fderiv_eq, fderiv_id]
  have hcurve : HasDerivAt (fun t => Ψ t x) (W x) 0 := hgen.self_of_nhds
  have hΩcurve : HasDerivAt (fun t => Ω (Ψ t x)) (fderiv ℝ Ω x (W x)) 0 := by
    exact hΩ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve hx.symm
  have hD : DifferentiableAt ℝ (fun t => fderiv ℝ (Ψ t) x) 0 :=
    (hΨ.fderiv (m := 1) contDiffAt_const (by simp)).differentiableAt_one
  have hPB : DifferentiableAt ℝ
      (fun t => (Ω (Ψ t x)).compContinuousLinearMap (fderiv ℝ (Ψ t) x)) 0 :=
    hΩcurve.differentiableAt.continuousAlternatingMapCompContinuousLinearMap hD
  have hEval := fderiv_continuousAlternatingMap_apply_const_apply hPB ![a,b] (1 : ℝ)
  rw [fderiv_apply_one_eq_deriv, fderiv_apply_one_eq_deriv] at hEval
  rw [← hEval]
  have htuple (t : ℝ) :
      (Ω (Ψ t x)).compContinuousLinearMap (fderiv ℝ (Ψ t) x) ![a,b] =
        Ω (Ψ t x) ![fderiv ℝ (Ψ t) x a,fderiv ℝ (Ψ t) x b] := by
    change Ω (Ψ t x) (fun i => fderiv ℝ (Ψ t) x (![a,b] i)) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  simp_rw [htuple]
  rw [deriv_twoForm_apply hΩcurve
    (hasDerivAt_spatialDerivative_of_initialVelocity hΨ hgen a)
    (hasDerivAt_spatialDerivative_of_initialVelocity hΨ hgen b)]
  simp only [hx, hDx, ContinuousLinearMap.id_apply]

end LowDimensionalTopology.Geometry.Teichmuller.OriginalWPCartanCalculus
