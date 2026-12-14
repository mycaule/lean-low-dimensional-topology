/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCuffFreeHomotopyClock
public import LowDimensionalTopology.Geometry.Teichmuller.MarkedGeodesicLengthReversal
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicNoncompactUniqueness
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalSimpleGeodesicTracePhase

/-! The oriented full free class determines the positive actual clock and
full original BV foot phase of a simple geodesic. An inverse-conjugating
hyperbolic SL2 matrix would have trace zero; the actual covering group
excludes it. Both central-sign branches of the real SL2 action are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic LiZhongQC

private theorem realSL_add_inv_eq_trace_smul (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (A : Matrix (Fin 2) (Fin 2) ℝ) + (A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ).val =
      Matrix.trace A.val • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two, add_comm]

private theorem realSL_ne_inv_of_trace_sq_gt_four
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (ht : 4 < (Matrix.trace A.val) ^ 2) : A ≠ A⁻¹ := by
  intro he
  have h00 := congrArg (fun B : Matrix.SpecialLinearGroup (Fin 2) ℝ => B.val 0 0) he
  have h01 := congrArg (fun B : Matrix.SpecialLinearGroup (Fin 2) ℝ => B.val 0 1) he
  have h10 := congrArg (fun B : Matrix.SpecialLinearGroup (Fin 2) ℝ => B.val 1 0) he
  simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] at h00 h01 h10
  change A.val 0 0 = A.val 1 1 at h00
  change A.val 0 1 = -A.val 0 1 at h01
  change A.val 1 0 = -A.val 1 0 at h10
  have hdet : A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using A.property
  have ha01 : A.val 0 1 = 0 := by linarith
  have ha10 : A.val 1 0 = 0 := by linarith
  rw [ha01, ha10, mul_zero, sub_zero] at hdet
  rw [Matrix.trace_fin_two] at ht
  nlinarith

/-- A genuine SL2 conjugator taking a hyperbolic matrix to its actual
inverse must be elliptic of trace zero. The full noncommutative matrix
relations and the literal inverse are retained. -/
theorem realSL_inverse_conjugator_trace_zero
    (A C : Matrix.SpecialLinearGroup (Fin 2) ℝ) (ht : 4 < (Matrix.trace A.val) ^ 2)
    (hconj : C * A * C⁻¹ = A⁻¹) : Matrix.trace C.val = 0 := by
  have hCA : C * A = A⁻¹ * C := by
    calc
      C * A = (C * A * C⁻¹) * C := by group
      _ = A⁻¹ * C := congrArg (fun B => B * C) hconj
  have hi : C * A⁻¹ * C⁻¹ = A := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg (fun B => B⁻¹) hconj
  have hCiA : C⁻¹ * A = A⁻¹ * C⁻¹ := by
    calc
      C⁻¹ * A = C⁻¹ * (C * A⁻¹ * C⁻¹) := congrArg (fun B => C⁻¹ * B) hi.symm
      _ = A⁻¹ * C⁻¹ := by group
  have hCAv : C.val * A.val = (A⁻¹).val * C.val := congrArg Subtype.val hCA
  have hCiAv : (C⁻¹).val * A.val = (A⁻¹).val * (C⁻¹).val := congrArg Subtype.val hCiA
  have hs : (C.val + (C⁻¹).val) * A.val = (A⁻¹).val * (C.val + (C⁻¹).val) := by
    rw [Matrix.add_mul, Matrix.mul_add, hCAv, hCiAv]
  rw [realSL_add_inv_eq_trace_smul, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one] at hs
  by_contra hc
  apply realSL_ne_inv_of_trace_sq_gt_four A ht
  apply Subtype.ext
  ext i j
  have he := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℝ => B i j) hs
  exact (mul_left_cancel₀ hc) he

/-- No member of an actual freely acting covering group conjugates a
hyperbolic full-period matrix to its inverse. -/
theorem realSL_not_inverse_conjugate_of_actsFreely
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)) (hfree : ActsFreely Γ)
    (A C : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hC : C ∈ Γ)
    (ht : 4 < (Matrix.trace A.val) ^ 2) : C * A * C⁻¹ ≠ A⁻¹ := by
  intro he
  have hc := realSL_inverse_conjugator_trace_zero A C ht he
  have h1 : C ≠ 1 := by
    intro h
    rw [h] at hc
    norm_num [Matrix.trace_fin_two] at hc
  have hn : C ≠ -1 := by
    intro h
    rw [h] at hc
    norm_num [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_fin_two] at hc
  have h := two_le_abs_slTrace_of_actsFreely hfree hC h1 hn
  have htr : slTrace C = Matrix.trace C.val := by rw [slTrace, Matrix.trace_fin_two]
  rw [htr, hc] at h
  norm_num at h

/-- An actual hyperbolic covered loop cannot be freely homotopic to its
own inverse on the unchanged surface. The argument uses the actual
covering-group conjugator and its free action, without a fundamental-group
presentation or an assumed orientation of a cuff clock. -/
theorem not_freelyHomotopic_reverse_of_hyperbolic_cover
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X}
    (hp : IsUniformization Γ p) (hfree : ActsFreely Γ)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hA : A ∈ Γ)
    (ht : 4 < (Matrix.trace A.val) ^ 2) (α : LiZhongQC.Loop X) (hcov : Covers p A α) :
    ¬ FreelyHomotopic α ⟨α.1, α.2.symm⟩ := by
  intro hfh
  obtain ⟨c, hc, hcp, hc1⟩ := Teichmuller.covers_reverse hcov
  let d : C(unitInterval, ℍ) :=
    ⟨fun t => c t, hc.comp_continuous continuous_subtype_val (fun t => t.property)⟩
  have hd (t : unitInterval) : p (d t) = α.2.symm t := by
    exact (hcp t t.property).trans (Path.extend_extends' α.2.symm t)
  obtain ⟨B, hB, hBd⟩ := s30a_fh_fwd hp hA hcov hfh d hd
  have hdend : d 1 = A⁻¹ • d 0 := hc1
  have hfix : (A * (B * A * B⁻¹)) • d 0 = d 0 := by
    rw [mul_smul, ← hBd, hdend, smul_inv_smul]
  rcases hfree (A * (B * A * B⁻¹))
    (Γ.mul_mem hA (Γ.mul_mem (Γ.mul_mem hB hA) (Γ.inv_mem hB))) (d 0) hfix with he | he
  · have hconj : B * A * B⁻¹ = A⁻¹ := by
      calc
        B * A * B⁻¹ = A⁻¹ * (A * (B * A * B⁻¹)) := by group
        _ = A⁻¹ := by rw [he, mul_one]
    exact realSL_not_inverse_conjugate_of_actsFreely Γ hfree A B hB ht hconj
  · have hconj : B * A * B⁻¹ = A⁻¹ * (-1) := by
      calc
        B * A * B⁻¹ = A⁻¹ * (A * (B * A * B⁻¹)) := by group
        _ = A⁻¹ * (-1) := congrArg (fun Q => A⁻¹ * Q) he
    have hmat : (B * A * B⁻¹).val = -(A⁻¹).val := by
      rw [hconj]
      change (A⁻¹).val * -(1 : Matrix (Fin 2) (Fin 2) ℝ) = -(A⁻¹).val
      simp
    have htr : Matrix.trace A.val = -Matrix.trace A.val := by
      calc
        Matrix.trace A.val = Matrix.trace (B * A * B⁻¹).val := (hSL_trace_conjugation A B).symm
        _ = Matrix.trace (-(A⁻¹).val) := congrArg Matrix.trace hmat
        _ = -Matrix.trace A.val := by rw [Matrix.trace_neg, hSL_trace_inverse]
    have hzero : Matrix.trace A.val = 0 := by linarith
    rw [hzero] at ht
    norm_num at ht

/-- An original full closed geodesic, on any actual original model, is
never freely homotopic to its reversed full traversal. Its genuine
hyperbolic period is produced from the original geodesic itself. -/
theorem OriginalClosedGeodesic.not_freelyHomotopic_reverse
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M) :
    ¬ FreelyHomotopic q.toLoop ⟨q.toLoop.1, q.toLoop.2.symm⟩ := by
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hA, hcov, _hne, ht⟩ := q.exists_actual_hyperbolic_cover hp
  exact not_freelyHomotopic_reverse_of_hyperbolic_cover hp (s27g_actsFreely hp) A hA ht q.toLoop hcov

/-- Oriented full free homotopy determines an actual positive full-period
clock between two given simple original geodesics. The negative clock
branch is excluded by the genuine covering-group geometry, rather than
assumed as an orientation certificate. -/
theorem OriginalClosedGeodesic.exists_positive_clock_of_freelyHomotopic
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q r : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
    (hfree : FreelyHomotopic q.toLoop r.toLoop) :
    ∃ τ : ℝ → ℝ, Continuous τ ∧ StrictMono τ ∧
      (∀ t, τ (t + 1) = τ t + 1) ∧ ∀ t, r.curve t = q.curve (τ t) := by
  have htrace := q.trace_eq_of_freelyHomotopic_general r hfree
  obtain ⟨τ, hτ, hpoint, hcases⟩ := q.exists_clock_of_simple_trace_eq r hq hr htrace
  rcases hcases with ⟨hm, hp⟩ | ⟨_hm, hp⟩
  · exact ⟨τ, hτ, hm, hp, hpoint⟩
  · exact False.elim (q.not_freelyHomotopic_reverse
      (s30b_fh_trans hfree (q.loop_freelyHomotopic_of_negative_reparam r.toLoop τ hτ hp
        (fun t => hpoint t))))

/-- The actual original full BV foot phase is determined by the oriented
free class of two given simple original geodesics. The true positive clock
is proved from free homotopy, and singular continuous clocks are retained. -/
theorem OriginalClosedGeodesic.phase_eq_of_freelyHomotopic
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q r : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X))
    (hfree : FreelyHomotopic q.toLoop r.toLoop)
    (c₀ c₁ : range q.curve) :
    originalCuffTwistPhase q hq c₀ c₁ =
      originalCuffTwistPhase r hr
        (originalCuffSameTraceFoot q r (q.trace_eq_of_freelyHomotopic_general r hfree) c₀)
        (originalCuffSameTraceFoot q r (q.trace_eq_of_freelyHomotopic_general r hfree) c₁) := by
  classical
  have htrace := q.trace_eq_of_freelyHomotopic_general r hfree
  have hlen := q.length_eq_of_simple_trace_eq r hq hr htrace
  obtain ⟨τ, hτc, hτm, _hτp, hpoint⟩ := q.exists_positive_clock_of_freelyHomotopic r hq hr hfree
  obtain ⟨γ, κ, hγ, hκc, hκm, hqproj, hκp⟩ := q.exists_actual_arclength_coordinate
  let ν : ℝ → ℝ := κ ∘ τ
  have hνc : Continuous ν := hκc.comp hτc
  have hνm : StrictMono ν := hκm.comp hτm
  have hrproj (t : ℝ) : M.halfPlaneCover (γ (ν t)) = r.curve t :=
    (hqproj (τ t)).trans (hpoint t).symm
  let foot := originalCuffSameTraceFoot q r htrace
  let time : range q.curve → ℝ := fun p => originalCuffPointTime r hr (foot p)
  have hcoordinate (p : range q.curve) :
      ((originalCuffLengthCoordinate q hq p : ℝ) : AddCircle q.length.toReal) =
        ((ν (time p) - κ 0 : ℝ) : AddCircle q.length.toReal) := by
    have hp : q.curve (τ (time p)) = p.val :=
      (hpoint (time p)).symm.trans (originalCuffPointTime_spec r hr (foot p))
    exact originalCuffLengthCoordinate_coe_of_arclength_parameter q hq hγ hκc hκm
      hqproj hκp p (τ (time p)) hp
  have hphaseq : originalCuffTwistPhase q hq c₀ c₁ =
      AddCircle.toCircle ((ν (time c₁) - ν (time c₀) : ℝ) : AddCircle q.length.toReal) := by
    unfold originalCuffTwistPhase originalCuffSignedDisplacement
    simp only [AddCircle.coe_sub]
    rw [hcoordinate c₁, hcoordinate c₀]
    congr 1
    rw [← AddCircle.coe_sub]
    congr 1
    ring
  have hphaser : originalCuffTwistPhase r hr (foot c₀) (foot c₁) =
      AddCircle.toCircle ((ν (time c₁) - ν (time c₀) : ℝ) : AddCircle q.length.toReal) := by
    unfold originalCuffTwistPhase
    rw [originalCuffSignedDisplacement_of_arclength_coordinate r hr hγ hνc hνm hrproj]
    rw [hlen]
  exact hphaseq.trans hphaser.symm

end LowDimensionalTopology.Geometry.Surfaces
