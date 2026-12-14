module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteHermitianConnection
public import LowDimensionalTopology.Geometry.Teichmuller.HolomorphicQuadraticCoordinates
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Cancellation of the first metric derivative

The quadratic coordinate correction cancels the two connection terms in
the real first derivative of the pulled-back Hermitian coefficient.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller.HolomorphicNormalCoordinates

/-- Metric compatibility makes the first derivative in the quadratic
coordinates vanish, for any two fixed coordinate vectors. -/
theorem quadraticMap_pairing_hasFDerivAt_zero {n : ℕ}
    (H : CoordinateSpace n → Matrix (Fin n) (Fin n) ℂ) (t : CoordinateSpace n)
    (hH : ∀ j k, DifferentiableAt ℝ (fun x => H x j k) t)
    (B : CoordinateSpace n →L[ℂ] CoordinateSpace n →L[ℂ] CoordinateSpace n)
    (hB : ∀ u v, B u v = B v u) (L : CoordinateSpace n ≃L[ℂ] CoordinateSpace n)
    (hcompat : ∀ w u v,
      (∑ j, ∑ k, u j * conj (v k) * fderiv ℝ (fun x => H x j k) t w) =
        pairing (H t) (B w u) v + pairing (H t) u (B w v))
    (u v : CoordinateSpace n) :
    HasFDerivAt (fun z => pairing (H (quadraticMap t B L z))
      (fderiv ℂ (quadraticMap t B L) z u)
      (fderiv ℂ (quadraticMap t B L) z v)) (0 : CoordinateSpace n →L[ℝ] ℂ) 0 := by
  classical
  let f := quadraticMap t B L
  let A (z : CoordinateSpace n) :=
    L.toContinuousLinearMap - (B (L z)).comp L.toContinuousLinearMap
  let V (a : CoordinateSpace n) :=
    ((B.flip (L a)).comp L.toContinuousLinearMap).restrictScalars ℝ
  let P (j : Fin n) :=
    (ContinuousLinearMap.proj j : CoordinateSpace n →L[ℂ] ℂ).restrictScalars ℝ
  let D (j k : Fin n) := fderiv ℝ (fun x => H x j k) t
  let Lr := L.toContinuousLinearMap.restrictScalars ℝ
  have hA (a : CoordinateSpace n) :
      HasFDerivAt (fun z => A z a) (-V a) 0 := by
    simpa only [A, V, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.flip_apply,
      ContinuousLinearEquiv.coe_coe] using
      ((V a).hasFDerivAt (x := 0)).const_sub (L a)
  have hA0 (a : CoordinateSpace n) : A 0 a = L a := by
    simp [A]
  have hu (j : Fin n) : HasFDerivAt (fun z => A z u j) ((P j).comp (-V u)) 0 :=
    (P j).hasFDerivAt.comp 0 (hA u)
  have hv (k : Fin n) : HasFDerivAt (fun z => conj (A z v k))
      (Complex.conjCLE.toContinuousLinearMap.comp ((P k).comp (-V v))) 0 :=
    Complex.conjCLE.hasFDerivAt.comp 0 ((P k).hasFDerivAt.comp 0 (hA v))
  have hf : HasFDerivAt f Lr 0 :=
    (quadraticMap_hasFDerivAt_zero t B hB L).restrictScalars ℝ
  have hHf (j k : Fin n) : HasFDerivAt (fun z => H (f z) j k)
      ((D j k).comp Lr) 0 := by
    have hh : HasFDerivAt (fun x => H x j k) (D j k) (f 0) := by
      simpa only [f, quadraticMap_zero] using (hH j k).hasFDerivAt
    exact hh.comp 0 hf
  let Q (j k : Fin n) : CoordinateSpace n →L[ℝ] ℂ :=
    (L u j * conj (L v k)) • (D j k).comp Lr + H t j k •
      (L u j • Complex.conjCLE.toContinuousLinearMap.comp ((P k).comp (-V v)) +
        conj (L v k) • (P j).comp (-V u))
  have hterm (j k : Fin n) :
      HasFDerivAt (fun z => A z u j * conj (A z v k) * H (f z) j k) (Q j k) 0 := by
    simpa only [Q, hA0, f, quadraticMap_zero] using
      ((hu j).fun_mul (hv k)).fun_mul (hHf j k)
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
    HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ => hterm j k))
  have hQ : (∑ j, ∑ k, Q j k) = 0 := by
    ext w
    simp only [Q, P, V, Lr, _root_.sum_apply,
      add_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, zero_apply, smul_eq_mul]
    calc
      (∑ j, ∑ k, (L u j * conj (L v k) * D j k (L w) + H t j k *
          (L u j * conj (-(B (L w) (L v) k)) +
            conj (L v k) * (-(B (L w) (L u) j))))) =
          (∑ j, ∑ k, L u j * conj (L v k) * D j k (L w)) -
            (pairing (H t) (B (L w) (L u)) (L v) +
              pairing (H t) (L u) (B (L w) (L v))) := by
        simp only [pairing, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        simp only [map_neg]
        ring
      _ = 0 := sub_eq_zero.mpr (hcompat (L w) (L u) (L v))
  rw [hQ] at hsum
  have hderiv : HasFDerivAt (fun z => pairing (H (f z)) (A z u) (A z v))
      (0 : CoordinateSpace n →L[ℝ] ℂ) 0 := hsum
  convert hderiv using 1
  funext z
  rw [(quadraticMap_hasFDerivAt t B hB L z).fderiv]

end LowDimensionalTopology.Geometry.Teichmuller.HolomorphicNormalCoordinates
