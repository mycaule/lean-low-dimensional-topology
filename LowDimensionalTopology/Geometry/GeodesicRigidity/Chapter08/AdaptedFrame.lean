module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter08.NativeReturnLines
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

open Set Metric Matrix
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn

open Hyperbolic Surfaces

noncomputable section

private def frameMatrix (x a : ℂ) (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![x.re - s * a.im, x.re + s * a.im, x.re + s * a.re;
    x.im + s * a.re, x.im - s * a.re, x.im + s * a.im;
    1, 1, 1]

private theorem frame_det (x a : ℂ) (s : ℝ) :
    (frameMatrix x a s).det = 2 * s ^ 2 * (a.re ^ 2 + a.im ^ 2) := by
  simp [det_fin_three, frameMatrix]
  ring

private theorem frame_columns (x a : ℂ) (s : ℝ) :
    (frameMatrix x a s).mulVec vertex = complexAffineLift (x + s • a) ∧
    (frameMatrix x a s).mulVec (base ![1, 0]) = complexAffineLift (x + s • (a * Complex.I)) ∧
    (frameMatrix x a s).mulVec (base ![0, 1]) = complexAffineLift (x - s • (a * Complex.I)) ∧
    (frameMatrix x a s).mulVec (base (param 1)) = (2 : ℝ) • complexAffineLift x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    simp [frameMatrix, base, vertex, param, mulVec, dotProduct, Fin.sum_univ_succ,
      complexAffineLift, Complex.mul_re, Complex.mul_im] <;> ring

private theorem frame_form (x a : ℂ) (s r : ℝ) (v : Plane) :
    affineForm a r ((frameMatrix x a s).mulVec v) =
      (a.re * x.re + a.im * x.im - r) * (v 0 + v 1 + v 2) +
        s * (a.re ^ 2 + a.im ^ 2) * v 2 := by
  simp [affineForm, frameMatrix, dotProduct, Fin.sum_univ_succ]
  ring

theorem finiteOver_lift {D : Set ℂ} {x : ℂ} (hx : x ∈ D) : complexAffineLift x ∈ finiteOver D := by
  refine ⟨one_ne_zero, ?_⟩
  simpa [affinePoint, complexAffineLift] using hx

theorem finiteOver_smul {D : Set ℂ} {v : Plane} (hv : v ∈ finiteOver D) {c : ℝ} (hc : c ≠ 0) :
    c • v ∈ finiteOver D := by
  have he : affinePoint (c • v) = affinePoint v := by
    apply Complex.ext
    · exact mul_div_mul_left _ _ hc
    · exact mul_div_mul_left _ _ hc
  exact ⟨mul_ne_zero hc hv.1, he.symm ▸ hv.2⟩

private theorem recover_parameter (E : Plane ≃L[ℝ] Plane) (t : ℝ)
    (hd : E (base (param t)) 2 ≠ 0) :
    let w := E.symm (complexAffineLift (affinePoint (E (base (param t)))))
    w 1 ≠ 0 ∧ w 0 / w 1 = t := by
  let v := E (base (param t))
  let w := E.symm (complexAffineLift (affinePoint v))
  have he : base (param t) = v 2 • w := by
    simpa only [E.symm_apply_apply, map_smul] using
      congrArg E.symm (column_eq_smul_affinePoint (E (base (param t))) hd)
  have h₀ : t = v 2 * w 0 := congrFun he 0
  have h₁ : 1 = v 2 * w 1 := congrFun he 1
  have hwd : w 1 ≠ 0 := fun h => one_ne_zero (h₁.trans (by rw [h, mul_zero]))
  refine ⟨hwd, (div_eq_iff hwd).mpr ?_⟩
  calc
    w 0 = (v 2 * w 1) * w 0 := by rw [← h₁, one_mul]
    _ = (v 2 * w 0) * w 1 := by ring
    _ = t * w 1 := by rw [← h₀]

theorem isEmbedding_arcParam (E : Plane ≃L[ℝ] Plane) {S : Set ℝ}
    (hd : ∀ t ∈ S, E (base (param t)) 2 ≠ 0) :
    Topology.IsEmbedding (fun t : S => affinePoint (E (base (param t.1)))) := by
  let f := fun t : S => affinePoint (E (base (param t.1)))
  have hc : Continuous (fun t : S => E (base (param t.1))) :=
    E.continuous.comp (continuous_base.comp (continuous_param.comp continuous_subtype_val))
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t =>
    ContinuousAt.comp' (f := fun u : S => E (base (param u.val)))
      (continuousAt_affinePoint _ (hd t.val t.2)) hc.continuousAt
  let w := fun z : range f => E.symm (complexAffineLift z.val)
  have hlift : Continuous complexAffineLift := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact Complex.continuous_re
    · exact Complex.continuous_im
    · exact continuous_const
  have hw : Continuous w := E.symm.continuous.comp (hlift.comp continuous_subtype_val)
  have hrec (t : S) := recover_parameter E t.val (hd t.val t.2)
  have hwd : ∀ z : range f, w z 1 ≠ 0 := by
    rintro ⟨_, t, rfl⟩
    exact (hrec t).1
  have hmem : ∀ z : range f, w z 0 / w z 1 ∈ S := by
    rintro ⟨_, t, rfl⟩
    exact (hrec t).2.symm ▸ t.2
  let inv := fun z : range f => (⟨w z 0 / w z 1, hmem z⟩ : S)
  have hinv : Continuous inv := (((continuous_apply 0).comp hw).div
    ((continuous_apply 1).comp hw) hwd).subtype_mk _
  have he : Function.LeftInverse inv (rangeFactorization f) := fun t => Subtype.ext (hrec t).2
  exact Topology.IsEmbedding.subtypeVal.comp (he.isEmbedding hinv (hf.subtype_mk _))

theorem exists_adapted_frame (L : HalfPlaneLine) {z₀ : ℍ} (hz : z₀ ∈ L.carrier)
    {D : Set ℂ} (hD : IsOpen D) (hx : halfPlaneKleinCoordinate z₀ ∈ D) :
    ∃ E : Plane ≃L[ℝ] Plane, E vertex ∈ finiteOver D ∧ E (base ![1, 0]) ∈ finiteOver D ∧
      E (base ![0, 1]) ∈ finiteOver D ∧
      E (base (param 1)) = (2 : ℝ) • complexAffineLift (halfPlaneKleinCoordinate z₀) ∧
      ∀ z : ℍ, z ∈ L.carrier ↔ height (E.symm (complexAffineLift (halfPlaneKleinCoordinate z))) =
        0 := by
  let x := halfPlaneKleinCoordinate z₀
  obtain ⟨a, r, ha, hL⟩ := L.klein_affine_equation
  let V := {s : ℝ | x + s • a ∈ D ∧ x + s • (a * Complex.I) ∈ D ∧
    x - s • (a * Complex.I) ∈ D}
  have hV : IsOpen V :=
    (hD.preimage (continuous_const.add (continuous_id.smul continuous_const))).inter
      ((hD.preimage (continuous_const.add (continuous_id.smul continuous_const))).inter
        (hD.preimage (continuous_const.sub (continuous_id.smul continuous_const))))
  have h0 : (0 : ℝ) ∈ V := by simpa [V] using And.intro hx (And.intro hx hx)
  obtain ⟨s, hsV, hs⟩ := dense_iff_inter_open.mp ((countable_singleton (0 : ℝ)).dense_compl ℝ)
    V hV ⟨0, h0⟩
  have hs' : s ≠ 0 := hs
  have hn : a.re ^ 2 + a.im ^ 2 = ‖a‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hsq : a.re ^ 2 + a.im ^ 2 ≠ 0 := hn.trans_ne (pow_ne_zero _ (norm_ne_zero_iff.mpr ha))
  have hd : (frameMatrix x a s).det ≠ 0 :=
    (frame_det x a s).trans_ne (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hs')) hsq)
  let M := frameMatrix x a s
  let e := M.toLinearEquiv' (M.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hd))
  let E := e.toContinuousLinearEquiv
  have hE (v : Plane) : E v = M.mulVec v := Matrix.toLin'_apply M v
  obtain ⟨hp, hb₀, hb₁, hmarked⟩ := frame_columns x a s
  refine ⟨E, ?_, ?_, ?_, (hE _).trans hmarked, ?_⟩
  · rw [hE, hp]
    exact finiteOver_lift hsV.1
  · rw [hE, hb₀]
    exact finiteOver_lift hsV.2.1
  · rw [hE, hb₁]
    exact finiteOver_lift hsV.2.2
  have hxr : a.re * x.re + a.im * x.im - r = 0 := by
    have h := (hL z₀).mp hz
    change inner ℝ a x = r at h
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im] at h
    linear_combination h
  intro z
  let v := complexAffineLift (halfPlaneKleinCoordinate z)
  have he := frame_form x a s r (E.symm v)
  change affineForm a r (M.mulVec (E.symm v)) = _ at he
  rw [← hE, E.apply_symm_apply, hxr, zero_mul, zero_add] at he
  calc
    z ∈ L.carrier ↔ affineForm a r v = 0 := by
      change z ∈ L.carrier ↔ affineForm a r (complexAffineLift (halfPlaneKleinCoordinate z)) = 0
      rw [affineForm_column, sub_eq_zero, hL]
    _ ↔ height (E.symm v) = 0 := by
      change affineForm a r v = 0 ↔ (E.symm v) 2 = 0
      rw [he, mul_eq_zero, or_iff_right (mul_ne_zero hs' hsq)]

theorem exists_embedded_klein_ball {X : Type*} [TopologicalSpace X] {R : RiemannSurface X}
    (B : HyperbolicSurfaceModel R) (z₀ : ℍ) {O : Set ℍ} (hO : IsOpen O) (hzO : z₀ ∈ O) :
    ∃ d : ℝ, 0 < d ∧ ball (halfPlaneKleinCoordinate z₀) d ⊆ ball 0 1 ∧
      halfPlaneKleinCoordinate ⁻¹' ball (halfPlaneKleinCoordinate z₀) d ⊆ O ∧
      InjOn B.halfPlaneCover
        (halfPlaneKleinCoordinate ⁻¹' ball (halfPlaneKleinCoordinate z₀) d) := by
  obtain ⟨U, hU, hzU, hinj⟩ := B.halfPlaneCover_covering.isLocalHomeomorph.isLocallyInjective z₀
  have hopen := isOpenEmbedding_halfPlaneKleinCoordinate.isOpenMap (U ∩ O) (hU.inter hO)
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds
    (mem_image_of_mem halfPlaneKleinCoordinate (show z₀ ∈ U ∩ O from ⟨hzU, hzO⟩)))
  have hpre {z : ℍ} (hz : halfPlaneKleinCoordinate z ∈ ball (halfPlaneKleinCoordinate z₀) d) :
      z ∈ U ∩ O := halfPlaneKleinCoordinate_injective.mem_set_image.mp (hball hz)
  refine ⟨d, hd, ?_, fun z h => (hpre h).2, hinj.mono (fun z h => (hpre h).1)⟩
  intro x hx
  rw [← range_halfPlaneKleinCoordinate]
  exact image_subset_range _ _ (hball hx)

end

end LowDimensionalTopology.Geometry.GeodesicRigidity.ArcReturn
