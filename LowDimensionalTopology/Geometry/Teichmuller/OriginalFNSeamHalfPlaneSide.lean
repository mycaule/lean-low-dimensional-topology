/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Statements.Teichmuller.OriginalFNBookLeftCopyTransport
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedPantsTopology
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalGeodesicTwistCollarMetric

/-! Every actual original seam lies strictly on one side of its positively
normalized full cuff axis. This follows from the unchanged original strict
interior and the actual covering axis, rather than from a preferred seam
parameter or a tangent sign. The negative inward germ is consequently
equivalent to the sign at any one strict interior parameter. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian

/-- A positive normalization of the same original full cuff period gives
exactly its actual complete trace as the projected imaginary axis. -/
theorem OriginalClosedGeodesic.trace_eq_normalized_vertical_image
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} (q : OriginalClosedGeodesic M)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (s : ℝ) (hs : 0 < s)
    (hAΓ : A ∈ Γ) (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    range q.curve =
      LiZhongQC.adjustProjection M.halfPlaneCover Q '' (HalfPlaneLine.vertical 0).carrier := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.compactSpace
  have hcentral (h : A = 1 ∨ A = -1) : False := by
    have hz := LiZhongQC.s30a_len_zero hp hAΓ
      (h.elim Or.inl (fun h => Or.inr (Or.inl h))) hcov
    exact q.length_pos_and_ne_top.1.ne'
      (q.length_eq_freeHomotopyLength.trans hz)
  have hh := LiZhongQC.s27f_hyp hp hAΓ
    (fun h => hcentral (Or.inl h)) (fun h => hcentral (Or.inr h))
  have habs : 2 < |Matrix.trace A.val| := by
    simpa only [LiZhongQC.IsHyperbolic, LiZhongQC.slTrace, Matrix.trace_fin_two] using hh
  have ht : 4 < (Matrix.trace A.val) ^ 2 := by
    nlinarith [sq_abs (Matrix.trace A.val)]
  have hA := realSLMobius_ne_one_of_trace_sq_gt_four A ht
  let C := Q * A * Q⁻¹
  have hC : realSLMobius C ≠ 1 := hSL_nontrivial_conjugation A Q hA
  have htC : 4 < (Matrix.trace C.val) ^ 2 := by
    dsimp only [C]
    rwa [hSL_trace_conjugation]
  have hDhyper := hQA ▸ (realSLMobius_hyperbolic_iff C hC).mpr htC
  have hD : realSLMobius (hLogDilationSL s) ≠ 1 := hDhyper.1.1
  have htD := (realSLMobius_hyperbolic_iff (hLogDilationSL s) hD).mp hDhyper
  have hCD := hHyperbolicAxis_eq_of_realSLMobius_eq C (hLogDilationSL s)
    hC hD htC htD hQA
  have haxis : (Q • · : ℍ → ℍ) '' (hHyperbolicAxis A hA ht).carrier =
      (HalfPlaneLine.vertical 0).carrier := by
    rw [← hLogDilationSL_hyperbolic_axis s hs hD htD, ← hCD,
      hHyperbolicAxis_conjugation A Q hA ht, HalfPlaneLine.realGLMap_carrier]
    rfl
  rw [q.trace_eq_axis_image_of_covers hp A hAΓ hA ht hcov, ← haxis, image_image]
  congr 1
  funext w
  change M.halfPlaneCover w = M.halfPlaneCover (Q⁻¹ • (Q • w))
  rw [inv_smul_smul]

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
    {inc : OriginalFNCuffIncidence g}

/-- The projected strict interior of the given seam avoids every actual
global cuff, including either occurrence of a self-glued cuff. -/
theorem OriginalFNRealization.projected_seam_interior_not_cuff
    (D : OriginalFNRealization M inc) (s : Fin (3 * g - 3) × Fin 2)
    (u : I) (hu : u ∈ Ioo (0 : I) 1) (j : Fin (3 * g - 3)) :
    (D.pants (inc.copy s).1).projection ((D.seam s).curve u) ∉ range (D.cuff j).curve := by
  have hin : (D.pants (inc.copy s).1).projection ((D.seam s).curve u) ∈
      (D.component (inc.copy s).1).val := by
    have hi := mem_image_of_mem (D.pants (inc.copy s).1).projection (D.seam_interior s u hu)
    exact (D.pants (inc.copy s).1).projection_kernel_image.le hi
  have hcomp := (D.component (inc.copy s).1).property
  obtain ⟨x, _hx, he⟩ := hcomp
  have hsub := connectedComponentIn_subset
    (⋃₀ range (fun k => range (D.cuff k).curve))ᶜ x
  rw [he] at hsub
  intro hj
  exact hsub hin ⟨range (D.cuff j).curve, mem_range_self j, hj⟩

/-- Any actual lift of the original seam under the given positive full
cuff normalization avoids the whole imaginary axis at every strict
interior time. No lift, endpoint tangent, or side witness is an input. -/
theorem OriginalFNRealization.normalized_seam_lift_re_ne_zero
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3))
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (s : ℝ) (hs : 0 < s)
    (hAΓ : A ∈ Γ) (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (Fuchsian.hLogDilationSL s))
    (c : Fin 2) (v : C(I, ℍ))
    (hv : ∀ u : I, LiZhongQC.adjustProjection M.halfPlaneCover Q (v u) =
      (D.pants (inc.copy (j, c)).1).projection ((D.seam (j, c)).curve u))
    (u : I) (hu : u ∈ Ioo (0 : I) 1) : (v u : ℂ).re ≠ 0 := by
  intro hz
  have htrace := (D.cuff j).trace_eq_normalized_vertical_image hp A Q s hs hAΓ hcov hQA
  apply D.projected_seam_interior_not_cuff (j, c) u hu j
  rw [← hv, htrace]
  exact ⟨v u, hz, rfl⟩

/-- A continuous actual seam lift has one strict half-plane sign along
its whole strict interior. In particular, an inward side cannot change
later along the same original seam. -/
theorem continuous_lift_strict_side_cases
    (v : C(I, ℍ)) (hne : ∀ u ∈ Ioo (0 : I) 1, (v u : ℂ).re ≠ 0) :
    (∀ u ∈ Ioo (0 : I) 1, (v u : ℂ).re < 0) ∨
      (∀ u ∈ Ioo (0 : I) 1, 0 < (v u : ℂ).re) := by
  have hc : Continuous (fun u : I => (v u : ℂ).re) :=
    Complex.continuous_re.comp (UpperHalfPlane.continuous_coe.comp v.continuous)
  have hsub : Ioo (0 : I) 1 ⊆
      {u | (v u : ℂ).re < 0} ∪ {u | 0 < (v u : ℂ).re} := by
    intro u hu
    exact lt_or_gt_of_ne (hne u hu)
  exact isPreconnected_Ioo.subset_or_subset
    (isOpen_lt hc continuous_const) (isOpen_lt continuous_const hc)
    (disjoint_left.mpr fun u hn hp => lt_asymm hn hp) hsub

/-- With the actual axis excluded on the strict interior, a negative
inward germ is equivalent to negativity at any specified interior time. -/
theorem continuous_lift_negative_germ_iff
    (v : C(I, ℍ)) (hne : ∀ u ∈ Ioo (0 : I) 1, (v u : ℂ).re ≠ 0)
    (t : I) (ht : t ∈ Ioo (0 : I) 1) :
    (∃ ε : ℝ, 0 < ε ∧
      ∀ u : I, 0 < (u : ℝ) → (u : ℝ) < ε → (v u : ℂ).re < 0) ↔
      (v t : ℂ).re < 0 := by
  obtain hn | hp := continuous_lift_strict_side_cases v hne
  · constructor
    · intro _
      exact hn t ht
    · intro _
      refine ⟨1, zero_lt_one, ?_⟩
      intro u hu0 hu1
      exact hn u ⟨hu0, hu1⟩
  · constructor
    · rintro ⟨ε, hε, hneg⟩
      obtain ⟨r, hr0, hr⟩ := exists_between (lt_min hε (show (0 : ℝ) < 1 by norm_num))
      have hrε : r < ε := hr.trans_le (min_le_left _ _)
      have hr1 : r < 1 := hr.trans_le (min_le_right _ _)
      let u : I := ⟨r, hr0.le, hr1.le⟩
      exact False.elim (lt_asymm (hneg u hr0 hrε) (hp u ⟨hr0, hr1⟩))
    · intro hneg
      exact False.elim (lt_asymm hneg (hp t ht))

/-- The original inward negative germ is a genuine whole-seam side:
it is equivalent to the real-coordinate sign at any given strict interior
point, for every actual positive full cuff normalization and actual lift. -/
theorem OriginalFNRealization.normalized_seam_lift_negative_germ_iff
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3))
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (s : ℝ) (hs : 0 < s)
    (hAΓ : A ∈ Γ) (hcov : LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (Fuchsian.hLogDilationSL s))
    (c : Fin 2) (v : C(I, ℍ))
    (hv : ∀ u : I, LiZhongQC.adjustProjection M.halfPlaneCover Q (v u) =
      (D.pants (inc.copy (j, c)).1).projection ((D.seam (j, c)).curve u))
    (t : I) (ht : t ∈ Ioo (0 : I) 1) :
    (∃ ε : ℝ, 0 < ε ∧
      ∀ u : I, 0 < (u : ℝ) → (u : ℝ) < ε → (v u : ℂ).re < 0) ↔
      (v t : ℂ).re < 0 :=
  continuous_lift_negative_germ_iff v
    (D.normalized_seam_lift_re_ne_zero j hp A Q s hs hAΓ hcov hQA c v hv) t ht

/-- The original book-left predicate can be checked at any single strict
interior parameter of the unchanged original seam, under precisely the
same universally quantified full periods, normalizations and lifts. -/
theorem OriginalFNCopyLeftGerm.iff_interior_sign
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3)) (left : Fin 2)
    (t : I) (ht : t ∈ Ioo (0 : I) 1) :
    OriginalFNCopyLeftGerm D j left ↔
      let := R.toRiemannAtlas.toChartedSpace
      ∀ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)),
        LiZhongQC.IsUniformization Γ M.halfPlaneCover →
        ∀ (A Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (s : ℝ),
          0 < s → A ∈ Γ →
          LiZhongQC.Covers M.halfPlaneCover A (D.cuff j).toLoop →
          realSLMobius (Q * A * Q⁻¹) = realSLMobius (Fuchsian.hLogDilationSL s) →
          ∀ (c : Fin 2) (v : C(I, ℍ)),
            (∀ u : I, LiZhongQC.adjustProjection M.halfPlaneCover Q (v u) =
              (D.pants (inc.copy (j, c)).1).projection ((D.seam (j, c)).curve u)) →
            (v 0 : ℂ).re = 0 → ((v t : ℂ).re < 0 ↔ c = left) := by
  let := R.toRiemannAtlas.toChartedSpace
  dsimp only [OriginalFNCopyLeftGerm]
  constructor
  · intro h Γ hp A Q s hs hAΓ hcov hQA c v hv h0
    exact (D.normalized_seam_lift_negative_germ_iff j hp A Q s hs hAΓ hcov hQA c v hv t ht).symm.trans
      (h Γ hp A Q s hs hAΓ hcov hQA c v hv h0)
  · intro h Γ hp A Q s hs hAΓ hcov hQA c v hv h0
    exact (D.normalized_seam_lift_negative_germ_iff j hp A Q s hs hAΓ hcov hQA c v hv t ht).trans
      (h Γ hp A Q s hs hAΓ hcov hQA c v hv h0)

end LowDimensionalTopology.Geometry.Teichmuller
