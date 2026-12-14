module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.VerticalCrossingTwistSigns

/-! An actual positive geodesic period gives a positive real determinant-one
vertical clock normalization. Actual crossing speeds and twist signs transport
through that same normalization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian Teichmuller.AngularTwist

set_option backward.isDefEq.respectTransparency false in
/-- A positive actual full period normalizes the entire oriented unit clock
by a real determinant-one matrix, with only one additive clock constant. -/
theorem IsHGeodesicParam.exists_positive_SL_clock_normalizer
    {γ : ℝ → ℍ} (hγ : IsHGeodesicParam γ)
    (D : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hD : realSLMobius D ≠ 1) (htD : 4 < (Matrix.trace D.val) ^ 2)
    (T : ℝ) (hT : 0 < T) (hperiod : ∀ u, γ (u + T) = D • γ u) :
    ∃ (Q : Matrix.SpecialLinearGroup (Fin 2) ℝ) (c : ℝ),
      ∀ u, Q • γ u = imaginaryAxisParam (u + c) := by
  obtain ⟨Q, s, hs, hQ⟩ := realSLMobius_hyperbolic_positive_log_normal_form D
    ((realSLMobius_hyperbolic_iff D hD).mpr htD)
  let δ : ℝ → ℍ := fun u => Q • γ u
  obtain ⟨haxis, _⟩ := equivariant_hGeodesic_axis_and_period D hD htD hγ T hperiod
  let L := (hHyperbolicAxis D hD htD).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ Q)
  have hδrange : range δ = L.carrier := by
    change range ((fun z : ℍ => Q • z) ∘ γ) = _
    rw [range_comp, haxis, HalfPlaneLine.realGLMap_carrier]
    rfl
  have hδ : IsHGeodesicParam δ :=
    ⟨(isometry_smul ℍ Q).comp hγ.1, hδrange.symm ▸ L.isHLine⟩
  have hact (z : ℍ) : (Q * D * Q⁻¹) • z = hLogDilationSL s • z :=
    congrArg (fun E : ℍ ≃ᵢ ℍ => E z) (hSLIsometry_eq_of_realSLMobius_eq _ _ hQ)
  have hδperiod (u : ℝ) : δ (u + T) = hLogDilationSL s • δ u := by
    change Q • γ (u + T) = hLogDilationSL s • (Q • γ u)
    rw [hperiod, ← hact]
    simp only [mul_smul, inv_smul_smul]
  have hlogtrace : Matrix.trace (hLogDilationSL s).val = 2 * Real.cosh s := by
    rw [Matrix.trace_fin_two]
    change Real.exp s + Real.exp (-s) = 2 * Real.cosh s
    rw [Real.cosh_eq]
    ring
  have htlog : 4 < (Matrix.trace (hLogDilationSL s).val) ^ 2 := by
    rw [hlogtrace]
    have hc := Real.one_lt_cosh.mpr hs.ne'
    nlinarith
  have hlog := realSLMobius_ne_one_of_trace_sq_gt_four (hLogDilationSL s) htlog
  have himagperiod (u : ℝ) : imaginaryAxisParam (u + 2 * s) =
      hLogDilationSL s • imaginaryAxisParam u := by
    simpa only [axisTwistMatrix, stripClock, one_mul, inv_one, mul_one, one_smul] using
      (axisTwistMatrix_clock 1 1 s u).symm
  obtain ⟨_, _, c, hc⟩ := equivariant_hGeodesic_unique_up_to_shift
    (hLogDilationSL s) hlog htlog hδ imaginaryAxisParam_isHGeodesicParam hT (by positivity)
    hδperiod himagperiod
  exact ⟨Q, c, hc⟩

end LowDimensionalTopology.Geometry.Hyperbolic

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Hyperbolic
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- Actual simultaneous real normalization preserves the bank speed. -/
theorem crossingSpeed_smul (γ : ℝ → ℍ) (Q B : Deck) (x : ℝ) :
    crossingSpeed (fun u => Q • γ u) (Q * B) x = crossingSpeed γ B x := by
  simp only [crossingSpeed, mul_inv_rev, mul_smul, inv_smul_smul]

set_option backward.isDefEq.respectTransparency false in
/-- A positive oriented vertical clock normalization makes every actual
positive-time crossing matrix coherent, without any direction assumption. -/
theorem axisTwistMatrix_signs_of_positive_clock_normalizer
    {γ : ℝ → ℍ} (Q : Deck) (c : ℝ)
    (hnorm : ∀ u, Q • γ u = imaginaryAxisParam (u + c))
    (B : Deck) (x : ℝ) (hx : γ x ∈ range (stripClock B))
    (hne : range γ ≠ range (stripClock B)) (t : ℝ) (ht : 0 < t) :
    let W := Q * axisTwistMatrix B (crossingSpeed γ B x) t * Q⁻¹
    0 < W 0 0 ∧ 0 < W 1 1 ∧ W 0 1 < 0 ∧ W 1 0 < 0 := by
  have hx' : imaginaryAxisParam (x + c) ∈ range (stripClock (Q * B)) := by
    obtain ⟨u, hu⟩ := hx
    refine ⟨u, ?_⟩
    change (Q * B) • imaginaryAxisParam u = imaginaryAxisParam (x + c)
    rw [mul_smul, ← hnorm]
    exact congrArg (Q • ·) hu
  have hγimage : (Q • · : ℍ → ℍ) '' range γ = range imaginaryAxisParam := by
    ext z
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u + c, (hnorm u).symm⟩
    · rintro ⟨u, rfl⟩
      refine ⟨γ (u - c), mem_range_self _, ?_⟩
      change Q • γ (u - c) = imaginaryAxisParam u
      rw [hnorm, sub_add_cancel]
  have hBimage : (Q • · : ℍ → ℍ) '' range (stripClock B) = range (stripClock (Q * B)) := by
    rw [← range_comp]
    congr 1
    funext u
    simp only [stripClock, Function.comp_apply, mul_smul]
  have hne' : range imaginaryAxisParam ≠ range (stripClock (Q * B)) := by
    intro h
    apply hne
    apply (Set.image_injective.mpr (isometry_smul ℍ Q).injective)
    exact hγimage.trans (h.trans hBimage.symm)
  have hv : crossingSpeed γ B x = crossingSpeed imaginaryAxisParam (Q * B) (x + c) := by
    rw [← crossingSpeed_smul γ Q B x]
    unfold crossingSpeed
    dsimp only
    rw [hnorm]
    congr 3
    ring
  have hmatrix : Q * axisTwistMatrix B (crossingSpeed γ B x) t * Q⁻¹ =
      axisTwistMatrix (Q * B) (crossingSpeed γ B x) t := by
    unfold axisTwistMatrix
    group
  dsimp only
  rw [hmatrix, hv]
  exact axisTwistMatrix_signs_of_vertical_crossing (Q * B) (x + c) hx' hne' t ht

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
