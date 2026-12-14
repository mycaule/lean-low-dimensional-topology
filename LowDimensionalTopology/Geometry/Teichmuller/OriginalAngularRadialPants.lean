/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularPantsBoundaryStrip

/-! Positive radial correction paths preserve the actual source pants
inside its canonical collar. The argument uses the proved entire frontier
isolation and actual continuous paths, rather than an assumed collar model. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)

set_option backward.isDefEq.respectTransparency false in
/-- A connected actual curve that avoids an open set's frontier cannot
change membership in that set, or in its closure. -/
theorem continuous_curve_frontier_avoid_mem_iff
    {Y : Type} [TopologicalSpace Y] {U : Set Y} (hU : IsOpen U)
    (f : C(ℝ, Y)) (hf : ∀ r, f r ∉ frontier U) (r v : ℝ) :
    (f r ∈ U ↔ f v ∈ U) ∧ (f r ∈ closure U ↔ f v ∈ closure U) := by
  have hsub : range f ⊆ U ∪ (closure U)ᶜ := by
    rintro y ⟨a, rfl⟩
    by_cases ha : f a ∈ U
    · exact Or.inl ha
    · right
      intro hc
      exact hf a (hU.frontier_eq ▸ ⟨hc, ha⟩)
  have hcases := (isPreconnected_range f.continuous).subset_or_subset hU isClosed_closure.isOpen_compl
    (disjoint_left.mpr fun y hy hyc => hyc (subset_closure hy)) hsub
  rcases hcases with h | h
  · have hr := h (mem_range_self r)
    have hv := h (mem_range_self v)
    exact ⟨iff_of_true hr hv, iff_of_true (subset_closure hr) (subset_closure hv)⟩
  · have hr := h (mem_range_self r)
    have hv := h (mem_range_self v)
    exact ⟨iff_of_false (fun hu => hr (subset_closure hu)) (fun hu => hv (subset_closure hu)),
      iff_of_false hr hv⟩

set_option backward.isDefEq.respectTransparency false in
/-- Both prescribed corrections are genuinely positive radial maps. -/
theorem bookAngularHalfCollarCorrection_exists_positive_radial_factor
    (θ : Width) (t : ℝ) (left c : Fin 2) (z : ℍ) :
    ∃ a : {r : ℝ // 0 < r}, bookAngularHalfCollarCorrection θ t left c z = a • z := by
  classical
  by_cases h : c = left
  · change ∃ a : {r : ℝ // 0 < r}, (if c = left then leftAngularHalfCollarCorrection θ t
      else rightAngularHalfCollarCorrection θ t) z = a • z
    rw [ite_eq_left h]
    obtain ⟨a, ha⟩ := elementaryMap_exists_positive_radial_factor θ (-t)
      (verticalDilationSL (Real.exp (-t)) (Real.exp_pos _) • z)
    refine ⟨⟨(a : ℝ) * Real.exp (-t), mul_pos a.property (Real.exp_pos _)⟩, ?_⟩
    change elementaryMap θ (-t) (verticalDilationSL (Real.exp (-t)) (Real.exp_pos _) • z) = _
    rw [ha]
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_pos_real_smul, Complex.real_smul, verticalDilationSL_coe,
      UpperHalfPlane.coe_pos_real_smul, Complex.real_smul, Complex.ofReal_mul, mul_assoc]
  · simp only [bookAngularHalfCollarCorrection, ite_eq_right h]
    exact elementaryMap_exists_positive_radial_factor θ (-t) z

set_option backward.isDefEq.respectTransparency false in
/-- Within the actual isolated frontier strip, every positive radial
move preserves membership in the same original open pants and its closure. -/
theorem originalPants_radial_mem_iff
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} {P : Set X}
    (hP : IsHyperbolicPairOfPants M P) (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {x : X} (hx : x ∈ frontier P)
    (htrace : range q.curve = connectedComponentIn (frontier P) x)
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (z : ℍ) (hz : z ∈ hCanonicalRegion (hLogDilationSL s))
    (a : {r : ℝ // 0 < r}) :
    let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
    (pQ (a • z) ∈ P ↔ pQ z ∈ P) ∧
      (pQ (a • z) ∈ closure P ↔ pQ z ∈ closure P) := by
  let := R.toRiemannAtlas.toChartedSpace
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  have hfront := originalPants_normalized_strip_frontier hP q hq hx htrace hp A Q s hs hAΓ hcov hQA
  have hcan (b : {r : ℝ // 0 < r}) : b • z ∈ hCanonicalRegion (hLogDilationSL s) :=
    (positive_radial_mem_canonical_strip_iff s b z).mpr hz
  have hre (b : {r : ℝ // 0 < r}) : (b • z).re = (b : ℝ) * z.re := by
    rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      UpperHalfPlane.coe_re]
  by_cases hzero : z.re = 0
  · have hb (b : {r : ℝ // 0 < r}) : pQ (b • z) ∈ frontier P := by
      have haxis : b • z ∈ (HalfPlaneLine.vertical 0).carrier := by
        change (b • z).re = 0
        rw [hre, hzero, mul_zero]
      exact (hfront.symm ▸ haxis).2
    have hzfront : pQ z ∈ frontier P := by simpa only [one_smul] using hb 1
    have hafront := hb a
    exact ⟨iff_of_false ((hP.1.frontier_eq ▸ hafront).2)
      ((hP.1.frontier_eq ▸ hzfront).2),
      iff_of_true (frontier_subset_closure hafront) (frontier_subset_closure hzfront)⟩
  · let fH : ℝ → ℍ := fun r => (⟨Real.exp r, Real.exp_pos _⟩ : {b : ℝ // 0 < b}) • z
    have hfH : Continuous fH := by
      apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
      change Continuous (fun r : ℝ => ((Real.exp r : ℝ) : ℂ) * (z : ℂ))
      fun_prop
    let f : C(ℝ, X) := ⟨fun r => pQ (fH r),
      (LiZhongQC.adjustProjection_isUniformization hp Q).1.continuous.comp hfH⟩
    have hf (r : ℝ) : f r ∉ frontier P := by
      intro hr
      have he : fH r ∈ (HalfPlaneLine.vertical 0).carrier := hfront ▸ ⟨hcan _, hr⟩
      change (fH r).re = 0 at he
      have hh : Real.exp r * z.re = 0 := (hre _).symm.trans he
      exact hzero ((mul_eq_zero.mp hh).resolve_left (Real.exp_pos _).ne')
    have he := continuous_curve_frontier_avoid_mem_iff hP.1 f hf (Real.log (a : ℝ)) 0
    have hfa : fH (Real.log (a : ℝ)) = a • z := by
      have hepos : (⟨Real.exp (Real.log (a : ℝ)), Real.exp_pos _⟩ : {b : ℝ // 0 < b}) = a :=
        Subtype.ext (Real.exp_log a.property)
      exact congrArg (fun b : {r : ℝ // 0 < r} => b • z) hepos
    have hf0 : fH 0 = z := by
      have hepos : (⟨Real.exp 0, Real.exp_pos _⟩ : {b : ℝ // 0 < b}) = 1 :=
        Subtype.ext Real.exp_zero
      change (⟨Real.exp 0, Real.exp_pos _⟩ : {b : ℝ // 0 < b}) • z = z
      rw [hepos, one_smul]
    change (pQ (fH (Real.log (a : ℝ))) ∈ P ↔ pQ (fH 0) ∈ P) ∧
      (pQ (fH (Real.log (a : ℝ))) ∈ closure P ↔ pQ (fH 0) ∈ closure P) at he
    rwa [hfa, hf0] at he

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
