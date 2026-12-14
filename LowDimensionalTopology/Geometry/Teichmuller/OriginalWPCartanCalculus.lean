module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Complex.Basic

/-!
# Two-form calculus in the original finite coordinate model

The two terms of the Cartan expression and the vector-field evaluation
expression agree with the same explicit first derivative formula. These
identities use the ordinary exterior derivative and actual vector fields.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace LowDimensionalTopology.Geometry.Teichmuller.OriginalWPCartanCalculus

variable {n : ℕ}
local notation "E" => Fin n → ℂ

private theorem twoForm_swap (A : E [⋀^Fin 2]→L[ℝ] ℝ) (a b : E) :
    A ![a,b] = -A ![b,a] := by
  simpa only [ContinuousAlternatingMap.coe_toAlternatingMap,
    Matrix.cons_cons_comp_swap_zero_one] using
    A.toAlternatingMap.map_swap ![b,a] (by decide : (0 : Fin 2) ≠ 1)

/-- Differentiating a two-form evaluated on two varying vectors. -/
theorem fderiv_twoForm_apply
    {Ω : E → E [⋀^Fin 2]→L[ℝ] ℝ} {Y Z : E → E} {x : E}
    (hΩ : DifferentiableAt ℝ Ω x)
    (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x) (a : E) :
    fderiv ℝ (fun z => Ω z ![Y z,Z z]) x a =
      (fderiv ℝ Ω x a) ![Y x,Z x] +
        Ω x ![fderiv ℝ Y x a,Z x] + Ω x ![Y x,fderiv ℝ Z x a] := by
  let v : Fin 2 → E → E := ![Y,Z]
  have hv (i : Fin 2) : DifferentiableAt ℝ (v i) x := by
    fin_cases i
    · exact hY
    · exact hZ
  have h0 : Function.update (fun i => v i x) 0 (fderiv ℝ (v 0) x a) =
      ![fderiv ℝ Y x a,Z x] := by
    funext i
    fin_cases i <;> simp [v]
  have h1 : Function.update (fun i => v i x) 1 (fderiv ℝ (v 1) x a) =
      ![Y x,fderiv ℝ Z x a] := by
    funext i
    fin_cases i <;> simp [v]
  have hvec (z : E) : (fun i => v i z) = ![Y z,Z z] := by
    funext i
    fin_cases i <;> rfl
  have h := fderiv_continuousAlternatingMap_apply_apply hΩ hv a
  rw [Fin.sum_univ_two, h0, h1] at h
  simpa only [hvec, add_assoc] using h

private theorem extDeriv_one_apply
    {η : E → E [⋀^Fin 1]→L[ℝ] ℝ} {x : E}
    (hη : DifferentiableAt ℝ η x) (a b : E) :
    extDeriv η x ![a,b] =
      fderiv ℝ (fun z => η z ![b]) x a -
        fderiv ℝ (fun z => η z ![a]) x b := by
  have h0 : (0 : Fin 2).removeNth ![a,b] = ![b] := by
    ext i
    fin_cases i; rfl
  have h1 : (1 : Fin 2).removeNth ![a,b] = ![a] := by
    ext i
    fin_cases i; rfl
  rw [extDeriv_apply hη]
  simp [Fin.sum_univ_two, h0, h1, sub_eq_add_neg]

private theorem extDeriv_two_apply
    {Ω : E → E [⋀^Fin 2]→L[ℝ] ℝ} {x : E}
    (hΩ : DifferentiableAt ℝ Ω x) (u a b : E) :
    extDeriv Ω x ![u,a,b] =
      (fderiv ℝ Ω x u) ![a,b] - (fderiv ℝ Ω x a) ![u,b] +
        (fderiv ℝ Ω x b) ![u,a] := by
  have h0 : (0 : Fin 3).removeNth ![u,a,b] = ![a,b] := by
    ext i
    fin_cases i <;> rfl
  have h1 : (1 : Fin 3).removeNth ![u,a,b] = ![u,b] := by
    ext i
    fin_cases i <;> rfl
  have h2 : (2 : Fin 3).removeNth ![u,a,b] = ![u,a] := by
    ext i
    fin_cases i <;> rfl
  rw [extDeriv_apply hΩ]
  simp [Fin.sum_univ_three, h0, h1, h2,
    fderiv_continuousAlternatingMap_apply_const_apply hΩ, sub_eq_add_neg]

/-- The Cartan expression for a two-form is its explicit coordinate derivative. -/
theorem cartan_twoForm_apply
    {Ω : E → E [⋀^Fin 2]→L[ℝ] ℝ} {W : E → E} {x : E}
    (hΩ : DifferentiableAt ℝ Ω x) (hW : DifferentiableAt ℝ W x) (a b : E) :
    extDeriv (fun z => (Ω z).curryLeft (W z)) x ![a,b] +
        extDeriv Ω x ![W x,a,b] =
      (fderiv ℝ Ω x (W x)) ![a,b] +
        Ω x ![fderiv ℝ W x a,b] + Ω x ![a,fderiv ℝ W x b] := by
  let curry : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ :=
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (n := 1)).toContinuousLinearMap
  have hc : ContDiff ℝ 1 curry :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) («E» := E [⋀^Fin 2]→L[ℝ] ℝ)
      (F := E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ) (n := 1) curry
  have hcurry : DifferentiableAt ℝ (fun z => curry (Ω z)) x :=
    hc.differentiable_one.differentiableAt.comp x hΩ
  have hη : DifferentiableAt ℝ (fun z => (Ω z).curryLeft (W z)) x := by
    change DifferentiableAt ℝ (fun z => curry (Ω z) (W z)) x
    exact hcurry.clm_apply hW
  rw [extDeriv_one_apply hη, extDeriv_two_apply hΩ]
  change
    fderiv ℝ (fun z => Ω z ![W z,b]) x a -
        fderiv ℝ (fun z => Ω z ![W z,a]) x b + _ = _
  rw [fderiv_twoForm_apply hΩ hW (differentiableAt_const b),
    fderiv_twoForm_apply hΩ hW (differentiableAt_const a)]
  have hzero (u : E) : Ω x ![u,0] = 0 :=
    (Ω x).toAlternatingMap.map_coord_zero 1 rfl
  simp only [fderiv_const_apply, zero_apply,
    hzero, add_zero]
  rw [twoForm_swap (Ω x) (fderiv ℝ W x b) a]
  ring

/-- The same explicit derivative equals the vector-field evaluation formula. -/
theorem evaluation_twoForm_apply
    {Ω : E → E [⋀^Fin 2]→L[ℝ] ℝ} {W Y Z : E → E} {x : E}
    (hΩ : DifferentiableAt ℝ Ω x)
    (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x) :
    (fderiv ℝ Ω x (W x)) ![Y x,Z x] +
        Ω x ![fderiv ℝ W x (Y x),Z x] +
        Ω x ![Y x,fderiv ℝ W x (Z x)] =
      fderiv ℝ (fun z => Ω z ![Y z,Z z]) x (W x) -
        Ω x ![VectorField.lieBracket ℝ W Y x,Z x] -
        Ω x ![Y x,VectorField.lieBracket ℝ W Z x] := by
  rw [fderiv_twoForm_apply hΩ hY hZ]
  simp only [VectorField.lieBracket]
  have hleft (a b c : E) : Ω x ![a-b,c] = Ω x ![a,c] - Ω x ![b,c] := by
    change (Ω x).curryLeft (a-b) ![c] = _
    simp only [map_sub, ContinuousAlternatingMap.sub_apply]
    rfl
  have hright (a b c : E) : Ω x ![a,b-c] = Ω x ![a,b] - Ω x ![a,c] := by
    rw [twoForm_swap (Ω x) a (b-c), hleft,
      twoForm_swap (Ω x) b a, twoForm_swap (Ω x) c a]
    ring
  rw [hleft, hright]
  ring

end LowDimensionalTopology.Geometry.Teichmuller.OriginalWPCartanCalculus
