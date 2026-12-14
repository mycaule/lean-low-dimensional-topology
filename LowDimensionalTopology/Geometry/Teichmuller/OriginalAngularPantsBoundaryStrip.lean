/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularCollarDescent
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsBoundaryLifts
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ClosedPantsCuffProjectionHomeomorph

/-! The same prescribed original full-period frame isolates the whole
actual pants frontier, also for the noncompact intrinsic Nielsen model.
No replacement cuff, cover, canonical strip or orientation is chosen. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
/-- A given positive logarithmic dilation normal form is genuinely
projectively nontrivial; this requires no compactness of the surface. -/
theorem positive_normal_form_projectively_nontrivial
    (A Q : Deck) (s : ℝ) (hs : 0 < s)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    realSLMobius A ≠ 1 := by
  intro he
  have hD : realSLMobius (hLogDilationSL s) = realSLMobius (1 : Deck) := by
    rw [← hQA, map_mul, map_mul, map_inv, he, mul_one, mul_inv_cancel, map_one]
  have hgt : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs
  rcases (realSLMobius_eq_iff_sign (hLogDilationSL s) 1).mp hD with h | h
  · have heq := congrArg (fun B : Deck => B.val 0 0) h
    norm_num [hLogDilationSL] at heq
    linarith
  · have heq := congrArg (fun B : Deck => B.val 0 0) h
    norm_num [hLogDilationSL] at heq
    linarith

set_option backward.isDefEq.respectTransparency false in
/-- The complete normalized axis projects onto the unchanged full cuff
in an arbitrary original hyperbolic model, including a pants extension. -/
theorem originalCuff_normalized_axis_image
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    range q.curve =
      LiZhongQC.adjustProjection M.halfPlaneCover Q '' (HalfPlaneLine.vertical 0).carrier := by
  let := R.toRiemannAtlas.toChartedSpace
  have hA := positive_normal_form_projectively_nontrivial A Q s hs hQA
  have ht := q.trace_sq_gt_four_of_actual_covers hp A hAΓ hA hcov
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

set_option backward.isDefEq.respectTransparency false in
/-- The actual whole canonical collar projects to the actual original
metric collar for this very matrix and frame. -/
theorem originalCuff_normalized_strip_image
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    LiZhongQC.adjustProjection M.halfPlaneCover Q '' hCanonicalRegion (hLogDilationSL s) =
      q.tubularNeighborhood (collarHalfWidth q.length.toReal) := by
  let := R.toRiemannAtlas.toChartedSpace
  have hA := positive_normal_form_projectively_nontrivial A Q s hs hQA
  rw [q.tubularNeighborhood_collarHalfWidth_eq_canonical_image hp A hAΓ
    (q.trace_sq_gt_four_of_actual_covers hp A hAΓ hA hcov) hcov]
  apply subset_antisymm
  · rintro x ⟨z, hz, rfl⟩
    refine ⟨Q⁻¹ • z, ?_, rfl⟩
    rw [← hCanonicalRegion_congr _ _ hQA] at hz
    exact (hCanonicalRegion_conjugation_mem A Q (Q⁻¹ • z)).mp
      (by simpa only [smul_inv_smul] using hz)
  · rintro x ⟨z, hz, rfl⟩
    refine ⟨Q • z, ?_, by change M.halfPlaneCover (Q⁻¹ • (Q • z)) = _; rw [inv_smul_smul]⟩
    rw [← hCanonicalRegion_congr _ _ hQA]
    exact (hCanonicalRegion_conjugation_mem A Q z).mpr hz

set_option backward.isDefEq.respectTransparency false in
/-- On a real pants frontier, the given normalized full canonical strip
contains exactly its own axis, with every other intrinsic cuff excluded. -/
theorem originalPants_normalized_strip_frontier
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
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    hCanonicalRegion (hLogDilationSL s) ∩
        LiZhongQC.adjustProjection M.halfPlaneCover Q ⁻¹' frontier P =
      (HalfPlaneLine.vertical 0).carrier := by
  let := R.toRiemannAtlas.toChartedSpace
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  have haxis := originalCuff_normalized_axis_image q hp A Q s hs hAΓ hcov hQA
  have haxisS {z : ℍ} (hz : z.re = 0) : z ∈ hCanonicalRegion (hLogDilationSL s) := by
    rw [hCanonicalRegion_logDilation]
    change |Real.sinh s * z.re| < z.im
    simpa only [hz, mul_zero, abs_zero] using z.im_pos
  apply subset_antisymm
  · rintro z ⟨hz, hzf⟩
    have hzt : pQ z ∈ q.tubularNeighborhood (collarHalfWidth q.length.toReal) := by
      rw [← originalCuff_normalized_strip_image q hp A Q s hs hAΓ hcov hQA]
      exact ⟨z, hz, rfl⟩
    have hzq : pQ z ∈ range q.curve := by
      rw [← hP.frontier_inter_cuff_tube q hq hx htrace]
      exact ⟨hzf, hzt⟩
    rw [haxis] at hzq
    obtain ⟨w, hw, hwz⟩ := hzq
    obtain ⟨n, hn⟩ := (originalCuff_normalized_canonical_fibers q hq hp A Q s hs
      hAΓ hcov hQA w (haxisS hw) z hz).mp hwz
    change w.re = 0 at hw
    change z.re = 0
    rw [hn, ← UpperHalfPlane.coe_re, hLogDilationSL_coe]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      UpperHalfPlane.coe_re, hw, mul_zero]
  · intro z hz
    refine ⟨haxisS hz, ?_⟩
    apply connectedComponentIn_subset (frontier P) x
    rw [← htrace, haxis]
    exact ⟨z, hz, rfl⟩

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
