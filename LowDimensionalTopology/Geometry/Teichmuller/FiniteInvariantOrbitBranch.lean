/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariantOrbitSelector

/-! Recover the original coordinate germ near one orbit representative while vanishing on the other branches. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant

open MvPolynomial
variable {d : ℕ}
local notation "E" => Fin d → ℂ
local notation "P" => MvPolynomial (Fin d) ℂ
local notation "Z" => Option (Fin d) → ℂ

/-- The square of the separating sign minus one, together with the
centered coordinates multiplied by one plus the sign. -/
def branchPolys (x : E) (p : P) : Option (Fin d) → P
  | none => p ^ 2 - 1
  | some i => (p + 1) * (X i - C (x i))

def branchArgs (x : E) (p : P) (y : E) : Z :=
  fun i => eval y (branchPolys x p i)

def rootArg (z : Z) := rootNearOne (z none)

def restore (x : E) (z : Z) : E :=
  x + (rootArg z + 1)⁻¹ • (fun i => z (some i))

@[simp] theorem restore_zero (x : E) : restore x 0 = x := by
  ext i
  simp [restore]

theorem branchArgs_eq_zero {x y : E} {p : P}
    (hx : eval x p = 1) (hy : y ≠ x → eval y p = -1) : branchArgs x p y = 0 := by
  ext i
  by_cases h : y = x
  · cases i <;> simp [branchArgs, branchPolys, h, hx]
  · cases i <;> simp [branchArgs, branchPolys, hy h]

theorem analytic_rootArg : AnalyticAt ℂ (rootArg (d := d)) 0 :=
  analytic_rootNearOne.comp_of_eq ((ContinuousLinearMap.proj none : (Z) →L[ℂ] ℂ).analyticAt _) rfl

@[simp] theorem rootArg_zero : rootArg (0 : Z) = 1 := rootNearOne_zero

theorem analytic_restore (x : E) : AnalyticAt ℂ (restore x) 0 := by
  have h : AnalyticAt ℂ (fun z : Z => fun i : Fin d => z (some i)) 0 :=
    analyticAt_pi_iff.mpr fun i => (ContinuousLinearMap.proj (some i) : (Z) →L[ℂ] ℂ).analyticAt _
  exact analyticAt_const.add
    (((analytic_rootArg.add analyticAt_const).inv (by simp)).fun_smul h)

theorem rootArg_near {x y : E} {p : P} (hy : eval y p ^ 2 = 1) :
    ∀ᶠ z in 𝓝 y, rootArg (branchArgs x p z) = eval y p * eval z p := by
  filter_upwards [((AnalyticOnNhd.eval_mvPolynomial p) y (mem_univ _)).continuousAt
    |>.eventually (rootNearOne_sign hy)] with z hz
  simpa [rootArg, branchArgs, branchPolys] using hz

theorem restore_near {x : E} {p : P} (hx : eval x p = 1) :
    ∀ᶠ y in 𝓝 x, restore x (branchArgs x p y) = y := by
  have hn : eval x p + 1 ≠ 0 := by rw [hx]; norm_num
  have hc := (AnalyticOnNhd.eval_mvPolynomial p x (mem_univ _)).continuousAt
  filter_upwards [rootArg_near (x := x) (show eval x p ^ 2 = 1 by simp [hx]),
    (hc.add continuousAt_const).eventually_ne hn] with y hy hy'
  ext i
  simp only [restore, hy, hx, one_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [branchArgs, branchPolys, map_mul, map_add, map_one, map_sub, eval_X, eval_C]
  change eval y p + 1 ≠ 0 at hy'
  rw [inv_mul_cancel_left₀ hy', add_sub_cancel]

theorem branch_pair {x y : E} {p : P} (hx : eval x p = 1)
    (hy : y ≠ x → eval y p = -1) (f : E → ℂ) :
    ∀ᶠ z in 𝓝 y,
      f (restore x (branchArgs x p z)) +
        eval z p * (f (restore x (branchArgs x p z)) / rootArg (branchArgs x p z)) =
        if y = x then 2 * f z else 0 := by
  by_cases he : y = x
  · subst y
    have hc := (AnalyticOnNhd.eval_mvPolynomial p x (mem_univ _)).continuousAt
    filter_upwards [rootArg_near (x := x) (show eval x p ^ 2 = 1 by simp [hx]),
      hc.eventually_ne (show eval x p ≠ 0 by simp [hx]), restore_near hx] with z hz hz' hr
    rw [hr, hz, hx, one_mul, ite_eq_left rfl]
    change eval z p ≠ 0 at hz'
    field_simp
    ring
  · have hc := (AnalyticOnNhd.eval_mvPolynomial p y (mem_univ _)).continuousAt
    filter_upwards [rootArg_near (x := x) (show eval y p ^ 2 = 1 by simp [hy he]),
      hc.eventually_ne (show eval y p ≠ 0 by simp [hy he])] with z hz hz'
    rw [hz, hy he, ite_eq_right he]
    change eval z p ≠ 0 at hz'
    field_simp
    ring

end LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant
