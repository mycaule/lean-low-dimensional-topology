/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.AnalyticGermAction
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

/-! Integral fractions of analytic germs satisfy an actual local uniform bound. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Polynomial
open scoped Topology NNReal

namespace LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (z : E)

private def analyticRepresentatives : Subring (E → ℂ) where
  carrier := {f | AnalyticAt ℂ f z}
  zero_mem' := analyticAt_const
  one_mem' := analyticAt_const
  add_mem' := fun hf hg => hf.add hg
  mul_mem' := fun hf hg => hf.mul hg
  neg_mem' := fun hf => hf.neg

private def representativeGermHom : analyticRepresentatives z →+* analyticGerms z :=
  ((Germ.coeRingHom (𝓝 z)).comp (analyticRepresentatives z).subtype).codRestrict
    (analyticGerms z) (fun f => Subring.mem_map.mpr ⟨f.val, f.property, rfl⟩)

private theorem representativeGermHom_surjective : Function.Surjective (representativeGermHom z) := by
  rintro ⟨a, ha⟩
  obtain ⟨f, hf, rfl⟩ := Subring.mem_map.mp ha
  exact ⟨⟨f, hf⟩, rfl⟩

private def representativeEval (y : E) : analyticRepresentatives z →+* ℂ where
  toFun f := f.val y
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem monic_polynomial_bound
    (P : (analyticRepresentatives z)[X]) (hP : P.Monic) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 z, ∀ x : ℂ,
      (P.map (representativeEval z y)).IsRoot x → ‖x‖ ≤ C := by
  let N := P.natDegree
  let B : ℝ≥0 := ∑ i : Fin N, (‖(P.coeff i.val).val z‖₊ + 1)
  have hcoeff : ∀ᶠ y in 𝓝 z, ∀ i : Fin N,
      ‖(P.coeff i.val).val y‖₊ ≤ ‖(P.coeff i.val).val z‖₊ + 1 := by
    apply Filter.eventually_all.mpr
    intro i
    have hc : ContinuousAt (fun y => ‖(P.coeff i.val).val y‖₊) z :=
      (P.coeff i.val).property.continuousAt.nnNorm
    exact (hc.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le
  refine ⟨(B + 1 : ℝ≥0), hcoeff.mono ?_⟩
  intro y hy x hx
  let Q := P.map (representativeEval z y)
  have hQ : Q.Monic := hP.map _
  have hN : Q.natDegree = N := hP.natDegree_map _
  have hB : Q.cauchyBound ≤ B + 1 := by
    unfold Polynomial.cauchyBound
    rw [hQ.leadingCoeff, nnNorm_one, div_one, hN]
    refine add_le_add ?_ le_rfl
    apply Finset.sup_le
    intro i hi
    have hiN : i < N := Finset.mem_range.mp hi
    rw [Polynomial.coeff_map]
    have hsum : ‖(P.coeff i).val z‖₊ + 1 ≤ B := by
      exact Finset.single_le_sum (f := fun j : Fin N => ‖(P.coeff j.val).val z‖₊ + 1)
        (fun j _ => by positivity) (Finset.mem_univ (⟨i, hiN⟩ : Fin N))
    exact (hy ⟨i, hiN⟩).trans hsum
  exact_mod_cast (hx.norm_lt_cauchyBound hQ.ne_zero).le.trans hB

/-- A fraction integral over the actual analytic germ ring has representatives
whose quotient is uniformly bounded near the original base point. -/
theorem integral_fraction_eventually_bounded
    (F G : analyticGerms z) (hG : G ≠ 0)
    (hint : IsIntegral (analyticGerms z)
      (algebraMap (analyticGerms z) (FractionRing (analyticGerms z)) F /
        algebraMap (analyticGerms z) (FractionRing (analyticGerms z)) G))
    (f g : E → ℂ) (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (hFrep : Germ.coeRingHom (𝓝 z) f = F.val)
    (hGrep : Germ.coeRingHom (𝓝 z) g = G.val) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 z, g y ≠ 0 → ‖f y / g y‖ ≤ C := by
  classical
  let A := analyticGerms z
  let K := FractionRing A
  let φ := representativeGermHom z
  let fR : analyticRepresentatives z := ⟨f, hf⟩
  let gR : analyticRepresentatives z := ⟨g, hg⟩
  have hFφ : φ fR = F := Subtype.ext hFrep
  have hGφ : φ gR = G := Subtype.ext hGrep
  obtain ⟨P, hP, hroot⟩ := hint
  have hPlift : P ∈ Polynomial.lifts φ :=
    (Polynomial.mem_lifts P).mpr ((Polynomial.map_surjective φ (representativeGermHom_surjective z)) P)
  obtain ⟨Q, hQmap, _hdegree, hQ⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hPlift hP
  let H := (Q.scaleRoots gR).eval fR
  have hHzero : φ H = 0 := by
    apply IsFractionRing.injective A K
    rw [map_zero]
    have hclear := Polynomial.scaleRoots_eval₂_eq_zero_of_eval₂_div_eq_zero
      (IsFractionRing.injective A K) hroot (mem_nonZeroDivisors_iff_ne_zero.mpr hG)
    have hφlc : φ Q.leadingCoeff ≠ 0 := by rw [hQ.leadingCoeff, map_one]; exact one_ne_zero
    have he : φ H = (P.scaleRoots G).eval F := by
      rw [← Polynomial.eval_map_apply]
      rw [Polynomial.map_scaleRoots _ _ _ hφlc, hQmap, hGφ, hFφ]
    rw [he, ← Polynomial.eval₂_at_apply]
    exact hclear
  have hHnear : ∀ᶠ y in 𝓝 z, H.val y = 0 := by
    have hval := congrArg Subtype.val hHzero
    change Germ.coeRingHom (𝓝 z) H.val = 0 at hval
    rw [← Germ.coe_zero] at hval
    exact Germ.coe_eq.mp hval
  obtain ⟨C, hC⟩ := monic_polynomial_bound z Q hQ
  refine ⟨C, ?_⟩
  filter_upwards [hHnear, hC] with y hHy hCy hgy
  apply hCy
  let ev := representativeEval z y
  have hlc : ev Q.leadingCoeff ≠ 0 := by rw [hQ.leadingCoeff, map_one]; exact one_ne_zero
  have hscaled : ((Q.map ev).scaleRoots (g y)).eval (f y) = 0 := by
    change ((Q.map ev).scaleRoots (ev gR)).eval (ev fR) = 0
    rw [← Polynomial.map_scaleRoots Q gR ev hlc, Polynomial.eval_map_apply]
    exact hHy
  have he := (Q.map ev).scaleRoots_eval_mul (f y / g y) (g y)
  rw [mul_div_cancel₀ _ hgy, hscaled] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hgy)

end LowDimensionalTopology.Geometry.Teichmuller.QuotientGerm
