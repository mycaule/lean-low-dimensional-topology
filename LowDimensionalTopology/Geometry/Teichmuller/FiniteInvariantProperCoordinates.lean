/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariantMonicCoordinates
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Analysis.Normed.Group.Bounded

/-! Properness of the actual invariant polynomial coordinate map. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped BigOperators NNReal

namespace LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant

variable {d n : ℕ}

/-- A continuous root bound for a monic polynomial with polynomial coefficients. -/
def monicRootBound (r : Polynomial (MvPolynomial (Fin n) ℂ)) (y : Fin n → ℂ) : ℝ :=
  ((r.map (MvPolynomial.eval y)).cauchyBound : ℝ)

theorem continuous_monicRootBound (r : Polynomial (MvPolynomial (Fin n) ℂ)) (hr : r.Monic) :
    Continuous (monicRootBound r) := by
  have heq : monicRootBound r = fun y =>
      (((Finset.range r.natDegree).sup (fun i => ‖MvPolynomial.eval y (r.coeff i)‖₊) + 1 : ℝ≥0) : ℝ) := by
    funext y
    simp only [monicRootBound, Polynomial.cauchyBound, hr.natDegree_map,
      (hr.map _).leadingCoeff, nnNorm_one, div_one, Polynomial.coeff_map]
  rw [heq]
  apply continuous_subtype_val.comp
  exact (Continuous.finset_sup_apply (fun i _ => (MvPolynomial.continuous_eval (r.coeff i)).nnNorm)).add
    continuous_const

/-- The root bound controls every root of the specialized monic polynomial. -/
theorem norm_lt_monicRootBound (r : Polynomial (MvPolynomial (Fin n) ℂ)) (hr : r.Monic)
    (y : Fin n → ℂ) (z : ℂ) (hz : (r.map (MvPolynomial.eval y)).IsRoot z) :
    ‖z‖ < monicRootBound r y := by
  exact hz.norm_lt_cauchyBound (hr.map _).ne_zero

variable (K : Subgroup ((Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)))

/-- Full invariant coordinates are proper in the ordinary Euclidean topology. -/
theorem coordinates_isProperMap [Finite K] (gen : Fin n → invariantAlgebra K)
    (hgen : Function.Surjective (MvPolynomial.aeval (R := ℂ) gen)) :
    IsProperMap (coordinates K gen) := by
  classical
  choose r hr hrel using exists_monic_coordinate_relation K gen hgen
  have hc : Continuous (coordinates K gen) :=
    continuousOn_univ.mp (coordinates_analytic K gen).continuousOn
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hc, fun S hS => ?_⟩
  let B : (Fin n → ℂ) → ℝ := fun y => ∑ j : Fin d, monicRootBound (r j) y
  have hB : Continuous B := continuous_finsetSum _ (fun j _ => continuous_monicRootBound (r j) (hr j))
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hB.continuousOn
  apply isCompact_of_isClosed_isBounded (hS.isClosed.preimage hc)
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨max C 0, fun x hx => ?_⟩
  apply (pi_norm_le_iff_of_nonneg (le_max_right C 0)).mpr
  intro j
  have hj : monicRootBound (r j) (coordinates K gen x) ≤ B (coordinates K gen x) := by
    apply Finset.single_le_sum (fun k _ => ?_) (Finset.mem_univ j)
    exact NNReal.coe_nonneg _
  have hb := hC (coordinates K gen x) hx
  exact (norm_lt_monicRootBound (r j) (hr j) _ _ (hrel j x)).le.trans
    (hj.trans ((le_abs_self _).trans (hb.trans (le_max_left C 0))))

end LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant
