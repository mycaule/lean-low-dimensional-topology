module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter07.LocalProjectiveCarriers
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter07.ProjectivePencilCounting
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

public section

open Set Metric
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

open Hyperbolic Surfaces

noncomputable section

private def slopePoint (a : ℂ) (t r : ℝ) : ℂ := ⟨a.re + r, a.im + r * t⟩

private def slopePlane (a : ℂ) (t : ℝ) : Submodule ℝ (Fin 3 → ℝ) :=
  Submodule.span ℝ {complexAffineLift a, ![1, t, 0]}

private theorem slopePlane_finrank (a : ℂ) (t : ℝ) :
    Module.finrank ℝ (slopePlane a t) = 2 := by
  have hi : LinearIndependent ℝ ![complexAffineLift a, (![1, t, 0] : Fin 3 → ℝ)] := by
    apply LinearIndependent.pair_iff.mpr
    intro c d he
    have h₂ := congrFun he (2 : Fin 3)
    have h₀ := congrFun he (0 : Fin 3)
    change c * 1 + d * 0 = 0 at h₂
    change c * a.re + d * 1 = 0 at h₀
    have hc : c = 0 := by simpa only [mul_one, mul_zero, add_zero] using h₂
    exact ⟨hc, by simpa only [hc, zero_mul, zero_add, mul_one] using h₀⟩
  rw [slopePlane, ← Matrix.range_cons_cons_empty _ _ ![]]
  simp [finrank_span_eq_card hi]

private theorem slopePoint_mem_slopePlane (a : ℂ) (t r : ℝ) :
    complexAffineLift (slopePoint a t r) ∈ slopePlane a t := by
  apply Submodule.mem_span_pair.mpr
  refine ⟨1, r, ?_⟩
  funext i
  fin_cases i <;> simp [complexAffineLift, slopePoint]

private theorem exists_uncountable_slopes (a : ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hUn : U.Nonempty) :
    ∃ r : ℝ, r ≠ 0 ∧ ¬ {t : ℝ | slopePoint a t r ∈ U}.Countable := by
  obtain ⟨b, hb⟩ := hUn
  let V := (fun s : ℝ => b + (s : ℂ)) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_const.add Complex.continuous_ofReal)
  have h₀ : (0 : ℝ) ∈ V := by simpa [V] using hb
  obtain ⟨s, hs, hsne⟩ := ((countable_singleton (a.re - b.re)).dense_compl ℝ).inter_open_nonempty
    V hV ⟨0, h₀⟩
  let r := b.re + s - a.re
  have hr : r ≠ 0 := by
    intro h
    apply hsne
    change s = a.re - b.re
    dsimp [r] at h
    linarith
  let t := (b.im - a.im) / r
  have he : slopePoint a t r = b + (s : ℂ) := by
    apply Complex.ext
    · change a.re + r = b.re + s
      dsimp [r]
      ring
    · simp only [slopePoint, Complex.add_im, Complex.ofReal_im, add_zero]
      dsimp only [t]
      field_simp [hr]; ring
  have hcn : Continuous fun u : ℝ => slopePoint a u r := by
    simp only [slopePoint, Complex.mk_eq_add_mul_I]
    exact continuous_const.add ((Complex.continuous_ofReal.comp
      (continuous_const.add (continuous_const.mul continuous_id))).mul continuous_const)
  refine ⟨r, hr, real_open_not_countable (hU.preimage hcn) ⟨t, ?_⟩⟩
  change slopePoint a t r ∈ U
  rw [he]
  exact hs

theorem global_projective_cover_agreement {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (S : ClosedHyperbolicSurface X) (T : ClosedHyperbolicSurface Y)
    (f : X → Y) (hf : Function.Bijective f) (A : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    {U : Set ℂ} (hU : IsOpen U) (hUn : U.Nonempty) (hUd : U ⊆ ball 0 1)
    (hlocal : ∀ z, halfPlaneKleinCoordinate z ∈ U → ProjectiveCoverAgreementAt S T f A z)
    (hpres : ∀ L : HalfPlaneLine, ∃ M, f '' projectedCarrier S.model.halfPlaneCover L =
      projectedCarrier T.model.halfPlaneCover M) (z : ℍ) :
    ProjectiveCoverAgreementAt S T f A z := by
  classical
  let K := halfPlaneKleinCoordinate
  let a := K z
  let y := f (S.model.halfPlaneCover z)
  let E := K '' (T.model.halfPlaneCover ⁻¹' {y})
  let := T.model.halfPlaneDeckGroup_countable
  have hE : E.Countable := (projectionFiber_countable
    T.model.halfPlaneCover_eq_iff_exists_deck y).image K
  obtain ⟨r, hr, hslopes⟩ := exists_uncountable_slopes a hU hUn
  obtain ⟨q, hq, hd, hPq⟩ := projective_pencil_counting A a hE hslopes (by
    intro t ht
    have hb := hUd ht
    rw [← range_halfPlaneKleinCoordinate] at hb
    obtain ⟨x, hx⟩ := hb
    have hxz : x ≠ z := by
      intro h
      subst x
      have hreal := congrArg Complex.re hx
      change a.re = a.re + r at hreal
      exact hr (by linarith)
    have ha : complexAffineLift a ∈ slopePlane a t := Submodule.subset_span (mem_insert _ _)
    have hxt : complexAffineLift (K x) ∈ slopePlane a t := by
      change complexAffineLift (halfPlaneKleinCoordinate x) ∈ _
      rw [hx]
      exact slopePoint_mem_slopePlane a t r
    obtain ⟨L, hL⟩ := exists_halfPlaneLine_of_kleinPlane (slopePlane a t)
      (slopePlane_finrank a t) hxz hxt ha
    have hxU : K x ∈ U := by
      change halfPlaneKleinCoordinate x ∈ U
      rw [hx]
      exact ht
    obtain ⟨N, hN, hplane⟩ := local_projective_carrier S T f hf A hU hlocal L
      (slopePlane a t) (slopePlane_finrank a t) hL ⟨x, (hL x).mpr hxt, hxU⟩ (hpres L)
    have hy' : y ∈ projectedCarrier T.model.halfPlaneCover N := by
      rw [← hN]
      exact mem_image_of_mem f (mem_image_of_mem S.model.halfPlaneCover ((hL z).mpr ha))
    obtain ⟨w, hw, hwπ⟩ := hy'
    obtain ⟨v, hv, he⟩ := (hplane w).mp hw
    obtain ⟨c, d, hv'⟩ := Submodule.mem_span_pair.mp hv
    refine ⟨K w, ⟨w, hwπ, rfl⟩, c, d, ?_⟩
    calc
      _ = A.val.mulVec v := he.symm
      _ = _ := by rw [← hv', Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul])
  obtain ⟨w, hwπ, hwK⟩ := hq
  exact ⟨hd, w, hwK.trans hPq.symm, hwπ⟩

end

end LowDimensionalTopology.Geometry.GeodesicRigidity
