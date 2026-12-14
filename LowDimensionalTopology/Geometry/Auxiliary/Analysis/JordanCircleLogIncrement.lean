module

public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.CircleLogIncrement
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.ConformalClosedDiscLogIncrement
public import LowDimensionalTopology.Geometry.Quasiconformal.JordanUniformizerDiscCoordinates
public import LowDimensionalTopology.External.LiZhongQC.Lemmas.JordanBridge

/-!
# Nonzero logarithmic increments of embedded planar circles

An actual Jordan filling is parametrized by the existing conformal closed-disc
coordinate. The original boundary parametrization differs by an actual circle
homeomorphism, so its logarithmic increment retains one of the two orientations.
A point outside the filling gives zero increment by radial contraction.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Metric
open scoped Topology

namespace LowDimensionalTopology.Geometry.Auxiliary.Analysis
open LiZhongQC LowDimensionalTopology.Geometry.Quasiconformal

private theorem jordanCircle_discCoordinates
    {D : Set ℂ} (hD : IsJordanDomain D) (hDb : Bornology.IsBounded D)
    (c : C(Circle, ℂ)) (hc : Function.Injective c) (hcr : range c = frontier D)
    {p : ℂ} (hp : p ∈ D) :
    ∃ A : ℂ → ℂ, ContinuousOn A (closedBall 0 1) ∧
      InjOn A (closedBall 0 1) ∧ IsConformalOnto A unitDisc D ∧ A 0 = p ∧
      ∃ e : Circle ≃ₜ Circle, ∀ z : Circle, A (e z) = c z := by
  obtain ⟨φ, hφ, Φ, hΦ⟩ := uq_exists_uniformizer hD
  obtain ⟨A, hAc, hAi, hAconf, hA0, hAfr, _hAΦ⟩ :=
    jordanUniformizer_discCoordinates hD.1 hDb hφ hΦ hp
  have hmem (z : Circle) : (z : ℂ) ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.mpr (Circle.norm_coe z).le
  let F : C(Circle, ℂ) :=
    ⟨fun z => A z, hAc.comp_continuous continuous_subtype_val hmem⟩
  have hFi : Function.Injective F := by
    intro z w hzw
    exact Subtype.ext (hAi (hmem z) (hmem w) hzw)
  have hFr : range F = frontier D := by
    rw [← hAfr]
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.property, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  let ec : Circle ≃ₜ range c :=
    (c.continuous.isClosedEmbedding hc).isEmbedding.toHomeomorph
  let eF : Circle ≃ₜ range F :=
    (F.continuous.isClosedEmbedding hFi).isEmbedding.toHomeomorph
  let e : Circle ≃ₜ Circle :=
    ec.trans ((Homeomorph.setCongr (hcr.trans hFr.symm)).trans eF.symm)
  have he (z : Circle) : A (e z) = c z := by
    exact congrArg Subtype.val
      (eF.apply_symm_apply ((Homeomorph.setCongr (hcr.trans hFr.symm)) (ec z)))
  exact ⟨A, hAc, hAi, hAconf, hA0, e, he⟩

private theorem circle_fullTurn_period (e : Circle ≃ₜ Circle) :
    (e (Circle.exp (2 * Real.pi * 1)) : ℂ) =
      (e (Circle.exp (2 * Real.pi * 0)) : ℂ) := by
  have hturn : Circle.exp (2 * Real.pi) = 1 := by simp
  simp only [mul_one, mul_zero, Circle.exp_zero, hturn]

/-- About a point inside its actual Jordan filling, the full logarithmic
increment of an embedded boundary parametrization is one signed turn. -/
theorem jordanCircle_logIncrement_of_mem
    {D : Set ℂ} (hD : IsJordanDomain D) (hDb : Bornology.IsBounded D)
    (c : C(Circle, ℂ)) (hc : Function.Injective c) (hcr : range c = frontier D)
    {p : ℂ} (hp : p ∈ D) {L : ℝ → ℂ}
    (hL : ContinuousOn L (Icc 0 1))
    (hLe : ∀ t ∈ Icc (0 : ℝ) 1,
      Complex.exp (L t) = c (Circle.exp (2 * Real.pi * t)) - p) :
    L 1 - L 0 = 2 * Real.pi * Complex.I ∨
      L 1 - L 0 = -(2 * Real.pi * Complex.I) := by
  obtain ⟨A, hAc, hAi, hAconf, hA0, e, he⟩ :=
    jordanCircle_discCoordinates hD hDb c hc hcr hp
  let β : ℝ → ℂ := fun t => (e (Circle.exp (2 * Real.pi * t)) : ℂ)
  have hβc : ContinuousOn β (Icc 0 1) :=
    (continuous_subtype_val.comp
      (e.continuous.comp (Circle.exp.continuous.comp
        (continuous_const.mul continuous_id)))).continuousOn
  have hβper : β 1 = β 0 := circle_fullTurn_period e
  have hβn (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) : ‖β t‖ = 1 := Circle.norm_coe _
  obtain ⟨M, hM, hMe0⟩ := exists_continuousOn_log_lift hβc
    (fun t (_ht : t ∈ Icc (0 : ℝ) 1) => (Circle.coe_ne_zero _ : β t ≠ 0))
  have hMe (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Complex.exp (M t) = β t := by
    simpa only [sub_zero] using hMe0 t ht
  have hLeA (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Complex.exp (L t) = A (β t) - A 0 := by
    rw [hA0]
    change Complex.exp (L t) = A (e (Circle.exp (2 * Real.pi * t))) - p
    rw [he]
    exact hLe t ht
  have hEq := conformalClosedDisc_logIncrement hAc hAi hAconf.1
    hβc hβper hβn hM hL hMe hLeA
  rw [hEq]
  exact circleHomeomorph_logIncrement_eq_or_neg e hM hMe

/-- About a point outside the closed Jordan filling, the original boundary
traversal has zero logarithmic increment. -/
theorem jordanCircle_logIncrement_of_not_mem_closure
    {D : Set ℂ} (hD : IsJordanDomain D) (hDb : Bornology.IsBounded D)
    (c : C(Circle, ℂ)) (hc : Function.Injective c) (hcr : range c = frontier D)
    {p : ℂ} (hp : p ∉ closure D) {L : ℝ → ℂ}
    (hL : ContinuousOn L (Icc 0 1))
    (hLe : ∀ t ∈ Icc (0 : ℝ) 1,
      Complex.exp (L t) = c (Circle.exp (2 * Real.pi * t)) - p) :
    L 1 - L 0 = 0 := by
  obtain ⟨q, hq⟩ := hD.2.1.nonempty
  obtain ⟨A, hAc, _hAi, hAconf, _hA0, e, he⟩ :=
    jordanCircle_discCoordinates hD hDb c hc hcr hq
  have hAcl : closure unitDisc = closedBall (0 : ℂ) 1 := closure_ball 0 one_ne_zero
  have hAc' : ContinuousOn A (closure unitDisc) := hAcl.symm ▸ hAc
  have hAimage : A '' closedBall (0 : ℂ) 1 ⊆ closure D := by
    have h := hAc'.image_closure
    rwa [hAconf.2.2, hAcl] at h
  have hAavoid (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : A z ≠ p := by
    intro heq
    exact hp (heq ▸ hAimage ⟨z, hz, rfl⟩)
  let β : ℝ → ℂ := fun t => (e (Circle.exp (2 * Real.pi * t)) : ℂ)
  have hβc : ContinuousOn β (Icc 0 1) :=
    (continuous_subtype_val.comp
      (e.continuous.comp (Circle.exp.continuous.comp
        (continuous_const.mul continuous_id)))).continuousOn
  have hβper : β 1 = β 0 := circle_fullTurn_period e
  have hβn (t : ℝ) : ‖β t‖ = 1 := Circle.norm_coe _
  let K : ℝ → ℝ → ℂ := fun s t => A ((s : ℂ) * β t)
  have harg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
      (t : ℝ) : (s : ℂ) * β t ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_mul, hβn, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  have hKc : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1) :=
    hAc.comp
      ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
        (hβc.comp continuousOn_snd (fun _ hq => hq.2)))
      (fun z hz => harg z.1 hz.1 z.2)
  have hKper (s : ℝ) (_hs : s ∈ Icc (0 : ℝ) 1) : K s 1 = K s 0 := by
    simp only [K, hβper]
  have hKne (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
      (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) : K s t ≠ p := hAavoid _ (harg s hs t)
  let M : ℝ → ℂ := fun _ => Complex.log (A 0 - p)
  have hM : ContinuousOn M (Icc 0 1) := continuousOn_const
  have hMexp (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :
      Complex.exp (M t) = K 0 t - p := by
    simp only [M, K, Complex.ofReal_zero, zero_mul]
    exact Complex.exp_log (sub_ne_zero.mpr (hAavoid 0 (mem_closedBall_self zero_le_one)))
  have hLexp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Complex.exp (L t) = K 1 t - p := by
    simp only [K, Complex.ofReal_one, one_mul]
    change Complex.exp (L t) = A (e (Circle.exp (2 * Real.pi * t))) - p
    rw [he]
    exact hLe t ht
  have hEq := lift_change_eq_of_homotopy hKc hKper hKne hM hL hMexp hLexp
  simpa only [M, sub_self] using hEq.symm

/-- A nonzero logarithmic increment of an actual embedded planar circle is
exactly one signed full turn. This uses its actual parametrization. -/
theorem embeddedCircle_logIncrement_eq_or_neg
    (c : C(Circle, ℂ)) (hc : Function.Injective c) {p : ℂ}
    (havoid : ∀ z : Circle, c z ≠ p) {L : ℝ → ℂ}
    (hL : ContinuousOn L (Icc 0 1))
    (hLe : ∀ t ∈ Icc (0 : ℝ) 1,
      Complex.exp (L t) = c (Circle.exp (2 * Real.pi * t)) - p)
    (hne : L 1 - L 0 ≠ 0) :
    L 1 - L 0 = 2 * Real.pi * Complex.I ∨
      L 1 - L 0 = -(2 * Real.pi * Complex.I) := by
  have hCJ : IsJordanCurve (toExt (range c)) := by
    refine ⟨fun z : Circle => (c z : ExtPlane),
      OnePoint.continuous_coe.comp c.continuous, ?_, ?_⟩
    · intro z w hzw
      exact hc (OnePoint.coe_injective hzw)
    · ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨c z, mem_range_self z, rfl⟩
      · rintro ⟨z, ⟨w, rfl⟩, rfl⟩
        exact ⟨w, rfl⟩
  obtain ⟨D, E, hDo, hEo, hDc, hEc, hDE, hDC, hEC, hcover, hDb, _hEu⟩ :=
    jordan_curve_theorem_complex_bounded hCJ
  have hfront : frontier D = range c :=
    (frontier_pieces_eq_of_jordan_curve_theorem_complex hCJ
      hDo hEo hDc hEc hDE hDC hEC hcover).1
  have hD : IsJordanDomain D := by
    refine ⟨hDo, hDc, ?_⟩
    rw [frontier_toExt_of_isBounded' hDb hDo, hfront]
    exact hCJ
  have hpC : p ∉ range c := by
    rintro ⟨z, hz⟩
    exact havoid z hz
  have hpD : p ∈ D := by
    by_contra hp
    have hpcl : p ∉ closure D := by
      rw [closure_eq_self_union_frontier, hfront]
      exact fun h => h.elim hp hpC
    exact hne (jordanCircle_logIncrement_of_not_mem_closure hD hDb c hc
      hfront.symm hpcl hL hLe)
  exact jordanCircle_logIncrement_of_mem hD hDb c hc hfront.symm hpD hL hLe

end LowDimensionalTopology.Geometry.Auxiliary.Analysis
