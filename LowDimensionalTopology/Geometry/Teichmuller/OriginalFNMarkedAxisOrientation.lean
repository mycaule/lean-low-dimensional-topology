/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedCuffOrientation
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffNormalizerClock
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNSeamHalfPlaneSide

/-! # Increasing axis coordinates for an actual anchored marked lift

Both full-period positive axis clocks are constructed from the original
geodesics. The actual marked cuff clock has degree one. An integer full
period aligns its target lift with the specified axis anchor; actual
covering-lift uniqueness then identifies the entire real path.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian LiZhongQC

/-- A positive normalization of a covered original full period produces
an actual increasing and surjective logarithmic-height clock. -/
theorem original_positive_normalized_cuff_clock
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} (q : OriginalClosedGeodesic M)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ M.halfPlaneCover)
    (A Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (s : ℝ) (hs : 0 < s)
    (hAΓ : A ∈ Γ) (hcov : Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    ∃ κ : ℝ → ℝ, Continuous κ ∧ StrictMono κ ∧ Function.Surjective κ ∧
      (∀ t, adjustProjection M.halfPlaneCover Q (imaginaryAxisParam (κ t)) = q.curve t) ∧
      (∀ t, κ (t + 1) = κ t + q.length.toReal) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.compactSpace
  have hcentral (h : A = 1 ∨ A = -1) : False := by
    have hz := s30a_len_zero hp hAΓ (h.elim Or.inl (fun h => Or.inr (Or.inl h))) hcov
    exact q.length_pos_and_ne_top.1.ne' (q.length_eq_freeHomotopyLength.trans hz)
  have hh := s27f_hyp hp hAΓ
    (fun h => hcentral (Or.inl h)) (fun h => hcentral (Or.inr h))
  have habs : 2 < |Matrix.trace A.val| := by
    simpa only [LiZhongQC.IsHyperbolic, slTrace, Matrix.trace_fin_two] using hh
  have ht : 4 < (Matrix.trace A.val) ^ 2 := by nlinarith [sq_abs (Matrix.trace A.val)]
  have hA := realSLMobius_ne_one_of_trace_sq_gt_four A ht
  let n := Matrix.SpecialLinearGroup.mapGL ℝ Q
  have hn : 0 < n.val.det := by
    simpa only [n, ← Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.det_mapGL,
      Units.val_one] using (show (0 : ℝ) < 1 from zero_lt_one)
  have hact (t : ℝ) : normalizerGeodesic n (t + 2 * s) = A • normalizerGeodesic n t := by
    change Q⁻¹ • imaginaryAxisParam (t + 2 * s) = A • (Q⁻¹ • imaginaryAxisParam t)
    apply (hSLIsometry Q).injective
    change Q • (Q⁻¹ • imaginaryAxisParam (t + 2 * s)) =
      Q • (A • (Q⁻¹ • imaginaryAxisParam t))
    rw [smul_inv_smul]
    have he := congrArg (fun f : ℍ ≃ᵢ ℍ => f (imaginaryAxisParam t))
      ((hSLIsometry_eq_iff_projective _ _).mpr hQA)
    change (Q * A * Q⁻¹) • imaginaryAxisParam t =
      hLogDilationSL s • imaginaryAxisParam t at he
    have heq : Q • (A • (Q⁻¹ • imaginaryAxisParam t)) =
        hLogDilationSL s • imaginaryAxisParam t := by
      simpa only [mul_smul] using he
    rw [heq]
    apply UpperHalfPlane.ext
    rw [hLogDilationSL_coe, imaginaryAxisParam_coe, imaginaryAxisParam_coe,
      Real.exp_add, Complex.ofReal_mul]
    ring
  obtain ⟨κ, hκc, hκm, hproj, hper, _hlen⟩ :=
    q.exists_normalizer_arclength_clock_of_covers hp A hAΓ hA ht hcov n hn
      (2 * s) (mul_pos (by norm_num) hs) hact
  exact ⟨κ, hκc, hκm,
    positive_periodic_clock_surjective κ hκc hκm q.length.toReal q.length_toReal_pos hper,
    hproj, hper⟩

/-- Two actual positive full-axis clocks and an actual degree-one cuff
clock identify every point of an anchored covering lift on the axis.
The target clock is shifted by an integer whole original period. -/
theorem anchored_axis_lift_of_positive_clocks
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    (q : OriginalClosedGeodesic M) (r : OriginalClosedGeodesic N)
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → Y))
    (E : X ≃ₜ Y) (p₀ : ℍ → X) (p₁ : ℍ → Y) (hp₁ : IsCoveringMap p₁)
    (F : ℍ ≃ₜ ℍ) (hF : ∀ z, p₁ (F z) = E (p₀ z))
    (κ₀ κ₁ τ : ℝ → ℝ)
    (hκ₀c : Continuous κ₀) (hκ₀m : StrictMono κ₀) (hκ₀s : Function.Surjective κ₀)
    (hκ₁c : Continuous κ₁) (hκ₁m : StrictMono κ₁) (hκ₁s : Function.Surjective κ₁)
    (hτc : Continuous τ) (hτm : StrictMono τ)
    (hproj₀ : ∀ s, p₀ (imaginaryAxisParam (κ₀ s)) = q.curve s)
    (hproj₁ : ∀ s, p₁ (imaginaryAxisParam (κ₁ s)) = r.curve s)
    (hpoint : ∀ s, E (q.curve s) = r.curve (τ s))
    (hanchor : (F (imaginaryAxisParam 0)).re = 0) :
    ∃ κ : ℝ → ℝ, Continuous κ ∧ StrictMono κ ∧
      ∀ s, F (imaginaryAxisParam s) = imaginaryAxisParam (κ s) := by
  let K₀ : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective κ₀ hκ₀m hκ₀s
  let K₁ : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective κ₁ hκ₁m hκ₁s
  let s₀ := K₀.symm 0
  let a := K₁.symm (Real.log (F (imaginaryAxisParam 0)).im)
  have hzero : κ₀ s₀ = 0 := K₀.apply_symm_apply 0
  have ha : imaginaryAxisParam (κ₁ a) = F (imaginaryAxisParam 0) := by
    rw [show κ₁ a = Real.log (F (imaginaryAxisParam 0)).im from K₁.apply_symm_apply _]
    apply UpperHalfPlane.ext_re_im
    · simpa only [imaginaryAxisParam, UpperHalfPlane.mk_re, Complex.zero_re] using hanchor.symm
    · exact Real.exp_log (F (imaginaryAxisParam 0)).im_pos
  have htime : r.curve a = r.curve (τ s₀) := by
    rw [← hproj₁, ha, hF, ← hzero, hproj₀, hpoint]
  have hadd : (a : AddCircle (1 : ℝ)) = (τ s₀ : AddCircle (1 : ℝ)) := hr htime
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp hadd)
  have hshift : a = τ s₀ + (n : ℝ) := by
    change n • (1 : ℝ) = a - τ s₀ at hn
    rw [zsmul_eq_mul, mul_one] at hn
    linarith
  let f : ℝ → ℍ := fun s => F (imaginaryAxisParam (κ₀ s))
  let g : ℝ → ℍ := fun s => imaginaryAxisParam (κ₁ (τ s + (n : ℝ)))
  have hfc : Continuous f := F.continuous.comp (imaginaryAxisParam_isometry.continuous.comp hκ₀c)
  have hgc : Continuous g := imaginaryAxisParam_isometry.continuous.comp
    (hκ₁c.comp (hτc.add_const _))
  have hfg : p₁ ∘ f = p₁ ∘ g := by
    funext s
    dsimp only [f, g, Function.comp_apply]
    rw [hF, hproj₀, hproj₁, hpoint]
    simpa only [Int.cast_smul_eq_zsmul, smul_eq_mul, mul_one] using
      (r.periodic.int_mul n (τ s)).symm
  have hstart : f s₀ = g s₀ := by
    dsimp only [f, g]
    rw [hzero, ← hshift, ha]
  have heq : f = g := hp₁.eq_of_comp_eq hfc hgc hfg s₀ hstart
  let κ : ℝ → ℝ := fun s => κ₁ (τ (K₀.symm s) + (n : ℝ))
  refine ⟨κ, hκ₁c.comp ((hτc.comp K₀.symm.continuous).add_const _), ?_, ?_⟩
  · intro s t hst
    apply hκ₁m
    have hh := hτm (K₀.symm.strictMono hst)
    linarith only [hh]
  · intro s
    have he := congrFun heq (K₀.symm s)
    change F (imaginaryAxisParam (κ₀ (K₀.symm s))) = imaginaryAxisParam (κ s) at he
    have hh : κ₀ (K₀.symm s) = s := K₀.apply_symm_apply s
    rwa [hh] at he

/-- Every actual marked covering homeomorphism anchored on the two
specified positive full-period axes preserves their entire actual real
axis direction. Both original cuff records and the given lift are retained. -/
theorem OriginalFNMarkedTransport.anchored_normalized_axis_strictMono
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    {D₀ : OriginalFNRealization M inc} {m : MarkedRiemannSurface.{0, 0} R}
    {N : HyperbolicSurfaceModel m.surface.toRiemannSurface} {D : OriginalFNRealization N inc}
    (t : OriginalFNMarkedTransport D₀ m D) (j : Fin (3 * g - 3))
    {Γ₀ Γ₁ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hp₀ : let := R.toRiemannAtlas.toChartedSpace; IsUniformization Γ₀ M.halfPlaneCover)
    (hp₁ : let := m.surface.toRiemannAtlas.toChartedSpace; IsUniformization Γ₁ N.halfPlaneCover)
    (A₀ Q₀ A₁ Q₁ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (s₀ s₁ : ℝ) (hs₀ : 0 < s₀) (hs₁ : 0 < s₁)
    (hA₀ : A₀ ∈ Γ₀) (hA₁ : A₁ ∈ Γ₁)
    (hcov₀ : Covers M.halfPlaneCover A₀ (D₀.cuff j).toLoop)
    (hcov₁ : Covers N.halfPlaneCover A₁ (D.cuff j).toLoop)
    (hQ₀ : realSLMobius (Q₀ * A₀ * Q₀⁻¹) = realSLMobius (hLogDilationSL s₀))
    (hQ₁ : realSLMobius (Q₁ * A₁ * Q₁⁻¹) = realSLMobius (hLogDilationSL s₁))
    (F : ℍ ≃ₜ ℍ)
    (hF : ∀ z, adjustProjection N.halfPlaneCover Q₁ (F z) =
      t.map (adjustProjection M.halfPlaneCover Q₀ z))
    (hanchor : (F (imaginaryAxisParam 0)).re = 0) :
    ∃ κ : ℝ → ℝ, Continuous κ ∧ StrictMono κ ∧
      ∀ s, F (imaginaryAxisParam s) = imaginaryAxisParam (κ s) := by
  obtain ⟨κ₀, hκ₀c, hκ₀m, hκ₀s, hproj₀, _hper₀⟩ :=
    original_positive_normalized_cuff_clock (D₀.cuff j) hp₀ A₀ Q₀ s₀ hs₀ hA₀ hcov₀ hQ₀
  obtain ⟨κ₁, hκ₁c, hκ₁m, hκ₁s, hproj₁, _hper₁⟩ :=
    original_positive_normalized_cuff_clock (D.cuff j) hp₁ A₁ Q₁ s₁ hs₁ hA₁ hcov₁ hQ₁
  obtain ⟨τ, hτc, hτm, _hτp, hpoint⟩ := t.exists_positive_cuff_clock j
  let := m.surface.toRiemannAtlas.toChartedSpace
  exact anchored_axis_lift_of_positive_clocks (D₀.cuff j) (D.cuff j) (D.simple j) t.map
    _ _ (adjustProjection_isUniformization hp₁ Q₁).1 F hF κ₀ κ₁ τ
    hκ₀c hκ₀m hκ₀s hκ₁c hκ₁m hκ₁s hτc hτm hproj₀ hproj₁ hpoint hanchor

end LowDimensionalTopology.Geometry.Teichmuller
