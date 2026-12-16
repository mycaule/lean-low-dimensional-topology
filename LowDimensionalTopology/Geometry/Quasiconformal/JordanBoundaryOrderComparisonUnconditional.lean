/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Quasiconformal.ConformalDiscBoundaryOrientation
public import LowDimensionalTopology.Geometry.Quasiconformal.ConformalDiscBoundaryParametrization
public import LowDimensionalTopology.Geometry.Quasiconformal.JordanUniformizerDiscCoordinates
public import LowDimensionalTopology.Geometry.Quasiconformal.IntrinsicQuadrilateralData

/-!
# Positive Jordan winding order under the specified uniformizer

The given boundary loop is compared with the actual inverse conformal-disc
coordinate at its own winding point. Its logarithmic increment selects the
increasing circle lift, and the Cayley coordinate converts this to finite
real cyclic order. The converse uses the same disc coordinate and an actual
rotation of its boundary parametrization.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Metric
open scoped Real

namespace LowDimensionalTopology.Geometry.Quasiconformal
open LiZhongQC

private theorem jordanBoundary_reparametrization
    {D : Set ℂ} {A : ℂ → ℂ} (hAc : ContinuousOn A (closedBall 0 1))
    (hAi : InjOn A (closedBall 0 1)) (hfr : A '' sphere 0 1 = frontier D)
    {γ : Circle → ℂ} (hγc : Continuous γ) (hγi : Function.Injective γ)
    (hγr : range γ = frontier D) :
    ∃ e : Circle ≃ₜ Circle, ∀ z : Circle, A (e z) = γ z := by
  let c : Circle → ℂ := fun z => A z
  have hcD (z : Circle) : (z : ℂ) ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, Circle.norm_coe]
  have hcc : Continuous c := hAc.comp_continuous continuous_subtype_val hcD
  have hci : Function.Injective c := by
    intro z w h
    exact Circle.coe_injective (hAi (hcD z) (hcD w) h)
  have hcr : range c = frontier D := by
    change range (A ∘ ((↑) : Circle → ℂ)) = frontier D
    rw [range_comp, s24q_nb_range_circle, hfr]
  let ec := (hcc.isClosedEmbedding hci).isEmbedding.toHomeomorph
  let eg := (hγc.isClosedEmbedding hγi).isEmbedding.toHomeomorph
  have hrange : range γ = range c := hγr.trans hcr.symm
  let e : Circle ≃ₜ Circle := eg.trans ((Homeomorph.setCongr hrange).trans ec.symm)
  refine ⟨e, fun z => ?_⟩
  exact congrArg Subtype.val (ec.apply_symm_apply ((Homeomorph.setCongr hrange) (eg z)))

/-- Independent positive winding order on the original bounded Jordan
boundary agrees with finite real cyclic order under its supplied conformal
uniformizer and the same genuine homeomorphic boundary extension. -/
theorem jordanBoundaryOrderComparison :
    ∀ (D : Set ℂ) (v : Fin 4 → LiZhongQC.ExtPlane),
      LiZhongQC.IsJordanDomain D → Bornology.IsBounded D →
      (∀ i, v i ∈ frontier (LiZhongQC.toExt D)) →
      ∀ (φ : ℂ → ℂ) (Φ : LiZhongQC.ExtPlane → LiZhongQC.ExtPlane) (x : Fin 4 → ℝ),
        LiZhongQC.IsConformalOnto φ D LiZhongQC.upperHalf →
        LiZhongQC.IsHomeoExtension φ D LiZhongQC.upperHalf Φ →
        (∀ i, Φ (v i) = (((x i : ℝ) : ℂ) : LiZhongQC.ExtPlane)) →
        (HasPositiveJordanVertexOrder D v ↔ ∃ k : Fin 4, StrictMono (fun i => x (i + k))) := by
  intro D v hJ hDb hvfr φ Φ x hφ hΦ hΦv
  constructor
  · rintro ⟨γ, hγc, hγi, hγr, t, ht, htmem, hvt, p, hp, L, hLc, hLe, hLturn⟩
    obtain ⟨A, hAc, hAi, hA, hA0, hAfr, hAΦ⟩ :=
      jordanUniformizer_discCoordinates hJ.1 hDb hφ hΦ hp
    obtain ⟨e, he⟩ := jordanBoundary_reparametrization hAc hAi hAfr hγc hγi hγr
    have hLe' : ∀ s ∈ Icc (0 : ℝ) 1,
        Complex.exp (L s) = A (e (Circle.exp (2 * π * s))) - A 0 := by
      intro s hs
      rw [he, hA0]
      exact hLe s hs
    obtain ⟨F, hFm, hFper, hFexp⟩ :=
      conformalDiscBoundary_hasIncreasingLift hAc hAi hA.1 e hLc hLe' hLturn
    let q := φ p
    have hq : 0 < q.im := hφ.mapsTo hp
    let ζ : Fin 4 → ℂ := fun i => (e (Circle.exp (2 * π * t i)) : ℂ)
    have hζnorm : ∀ i, ‖ζ i‖ = 1 := fun _ => Circle.norm_coe _
    have hζv : ∀ i, (A (ζ i) : ExtPlane) = v i := by
      intro i
      change (A (e (Circle.exp (2 * π * t i))) : ExtPlane) = v i
      rw [he]
      exact (hvt i).symm
    have hζΦ : ∀ i, jordanCenteredCayleyExt q (ζ i : ExtPlane) = (x i : ℂ) := by
      intro i
      have hz : ζ i ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, hζnorm]
      exact (hAΦ (ζ i) hz).symm.trans ((congrArg Φ (hζv i)).trans (hΦv i))
    have hζne : ∀ i, ζ i ≠ 1 := by
      intro i hi
      have h := hζΦ i
      rw [hi, jordanCenteredCayleyExt_one] at h
      exact OnePoint.coe_ne_infty (x i : ℂ) h.symm
    let θ : Fin 4 → ℝ := fun i => F (2 * π * t i)
    have hθ : StrictMono θ := fun i j hij => hFm
      (mul_lt_mul_of_pos_left (ht hij) (by positivity))
    have hθwindow : θ 3 < θ 0 + 2 * π := by
      have htwindow : 2 * π * t 3 < 2 * π * t 0 + 2 * π := by
        nlinarith [Real.pi_pos, (htmem 3).2, (htmem 0).1]
      exact (hFm htwindow).trans_eq (hFper (2 * π * t 0))
    have hζθ : ∀ i, ζ i = Complex.exp (θ i * I) := fun i => hFexp (2 * π * t i)
    obtain ⟨y, hy, hcy⟩ := s24q_nb_x_cyc hθ hθwindow hζθ hζne
    have hxy : ∀ i, x i = q.im * y i + q.re := by
      intro i
      have h := (jordanCenteredCayleyExt_coe q (hζne i)).symm.trans (hζΦ i)
      have hc := OnePoint.coe_injective h
      rw [hcy i] at hc
      simpa using (congrArg Complex.re hc).symm
    obtain ⟨k, hk⟩ := hy
    refine ⟨k, fun i j hij => ?_⟩
    change x (i + k) < x (j + k)
    rw [hxy (i + k), hxy (j + k)]
    simpa only [add_comm] using add_lt_add_right (mul_lt_mul_of_pos_left (hk hij) hq) q.re
  · intro hx
    obtain ⟨p, hp⟩ := hJ.2.1.nonempty
    obtain ⟨A, hAc, hAi, hA, _hA0, hAfr, hAΦ⟩ :=
      jordanUniformizer_discCoordinates hJ.1 hDb hφ hΦ hp
    let q := φ p
    have hq : 0 < q.im := hφ.mapsTo hp
    have hvA : ∀ i, ∃ ζ : Circle, (A ζ : ExtPlane) = v i := by
      intro i
      have hv := hvfr i
      rw [frontier_toExt_of_isBounded hDb hJ.1] at hv
      obtain ⟨w, hw, hwv⟩ := hv
      rw [← hAfr] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      obtain ⟨ζ, hζ⟩ := s24q_nb_circ_of_norm (mem_sphere_zero_iff_norm.mp hz)
      exact ⟨ζ, by rw [hζ]; exact hwv⟩
    choose ζ hζv using hvA
    have hζΦ : ∀ i, jordanCenteredCayleyExt q ((ζ i : ℂ) : ExtPlane) = (x i : ℂ) := by
      intro i
      have hz : (ζ i : ℂ) ∈ closedBall 0 1 := by
        rw [mem_closedBall_zero_iff, Circle.norm_coe]
      exact (hAΦ (ζ i) hz).symm.trans ((congrArg Φ (hζv i)).trans (hΦv i))
    have hζne : ∀ i, (ζ i : ℂ) ≠ 1 := by
      intro i hi
      have h := hζΦ i
      rw [hi, jordanCenteredCayleyExt_one] at h
      exact OnePoint.coe_ne_infty (x i : ℂ) h.symm
    let y : Fin 4 → ℝ := fun i => (x i - q.re) / q.im
    have hy : CyclicStrictMono y := by
      obtain ⟨k, hk⟩ := hx
      refine ⟨k, fun i j hij => ?_⟩
      exact (div_lt_div_iff_of_pos_right hq).mpr (sub_lt_sub_right (hk hij) q.re)
    have hcy : ∀ i, cayleyInv (ζ i) = (y i : ℂ) := by
      intro i
      have h := (jordanCenteredCayleyExt_coe q (hζne i)).symm.trans (hζΦ i)
      have hc := OnePoint.coe_injective h
      change cayleyInv (ζ i) = (((x i - q.re) / q.im : ℝ) : ℂ)
      push_cast
      apply (eq_div_iff (Complex.ofReal_ne_zero.mpr hq.ne')).mpr
      linear_combination hc
    obtain ⟨s, hs, hswindow, hζs⟩ :=
      s24q_nb_y_unrotate (w := fun i => (ζ i : ℂ)) hy hcy hζne
    apply conformalDiscBoundary_positiveJordanOrder hAc hAi hA hAfr hs hswindow
    intro i
    rw [← hζs i]
    exact (hζv i).symm

end LowDimensionalTopology.Geometry.Quasiconformal
