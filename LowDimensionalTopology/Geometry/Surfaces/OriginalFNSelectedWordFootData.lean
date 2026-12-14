module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNActualWordComparisons
public import LowDimensionalTopology.Geometry.Teichmuller.HyperbolicAnalyticParameterFrame
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNRawFootPhaseFormula

/-! Actual selected seam-foot lifts on one fixed cuff word and its two
fixed original neighboring words, together with arbitrary positive frames. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius LiZhongQC
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- Evaluate the same original canonical free word in the actual target. -/
def originalFNWordValue {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g}
    {m : MarkedRiemannSurface.{0, 0} R} (P : NormalizedCanonicalFuchsianModel hg e m)
    (w : FreeGroup (StandardLabels g)) : Deck :=
  FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) w

/-- Actual feet on the SAME target main axis, joined perpendicularly to
the two fixed original neighboring axes. The target pants and its ordered
marking transport are retained, together with the exact foot projections. -/
structure OriginalFNWordFootLift
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc) (hg : 1 < g) (e : X ≃ₜ PolygonQuotient g)
    (j : Fin (3 * g - 3)) (w : FreeGroup (StandardLabels g))
    (v : Fin 2 → FreeGroup (StandardLabels g))
    (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m) where
  target : OriginalFNRealization P.model inc
  transport : OriginalFNMarkedTransport D₀ m target
  main_nontrivial : realSLMobius (originalFNWordValue P w) ≠ 1
  main_trace : 4 < (Matrix.trace (originalFNWordValue P w).val) ^ 2
  main_covers : Covers P.model.halfPlaneCover (originalFNWordValue P w) (target.cuff j).toLoop
  neighbor_nontrivial : ∀ s, realSLMobius (originalFNWordValue P (v s)) ≠ 1
  neighbor_trace : ∀ s, 4 < (Matrix.trace (originalFNWordValue P (v s)).val) ^ 2
  foot : Fin 2 → ℍ
  neighborFoot : Fin 2 → ℍ
  perpendicular : Fin 2 → HalfPlaneLine
  foot_projection : ∀ s, P.model.halfPlaneCover (foot s) = (target.foot (j, s)).val
  foot_ne_neighbor : ∀ s, foot s ≠ neighborFoot s
  main_orthogonal : ∀ s,
    (hHyperbolicAxis (originalFNWordValue P w) main_nontrivial main_trace).OrthogonalAt
      (perpendicular s) (foot s)
  neighbor_orthogonal : ∀ s,
    (hHyperbolicAxis (originalFNWordValue P (v s)) (neighbor_nontrivial s) (neighbor_trace s)).OrthogonalAt
      (perpendicular s) (neighborFoot s)
  axes_ne : ∀ s, hHyperbolicAxis (originalFNWordValue P w) main_nontrivial main_trace ≠
    hHyperbolicAxis (originalFNWordValue P (v s)) (neighbor_nontrivial s) (neighbor_trace s)

/-- The existing genuine fixed-word geometry gives all data in the record. -/
theorem OriginalFNFixedFootWordGeometry.nonempty_wordFootLift
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    {D₀ : OriginalFNRealization M inc} {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g}
    {j : Fin (3 * g - 3)} {w : FreeGroup (StandardLabels g)}
    {v : Fin 2 → FreeGroup (StandardLabels g)}
    (h : OriginalFNFixedFootWordGeometry D₀ hg e j w v)
    (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m) :
    Nonempty (OriginalFNWordFootLift D₀ hg e j w v m P) := by
  classical
  obtain ⟨D, t, hA, htA, hcov, hfeet⟩ := h m P
  choose hB htB u z N hu hne horthA horthB haxes using hfeet
  exact ⟨⟨D, t, hA, htA, hcov, hB, htB, u, z, N, hu, hne, horthA, horthB, haxes⟩⟩

/-- A positive expanding-eigenvector frame for the same actual main word. -/
structure OriginalFNPositiveWordFrame (A : Deck) where
  frame : Deck
  scalar : ℝ
  scalar_sign : scalar = 1 ∨ scalar = -1
  plus : ℝ
  minus : ℝ
  minus_pos : 0 < minus
  gap : minus < plus
  diagonal : frame⁻¹.val * (scalar • A.val) * frame.val = !![plus, 0; 0, minus]

theorem OriginalFNPositiveWordFrame.scalar_ne_zero {A : Deck} (E : OriginalFNPositiveWordFrame A) :
    E.scalar ≠ 0 := by rcases E.scalar_sign with h | h <;> rw [h] <;> norm_num

/-- Every actual hyperbolic main word admits such a positive frame; it is
not an extra geometric assumption on the target. -/
theorem exists_originalFNPositiveWordFrame (A : Deck) (ht : 4 < (Matrix.trace A.val) ^ 2) :
    Nonempty (OriginalFNPositiveWordFrame A) := by
  have hspec := rawHyperbolic_smul_SL_spec A 1 one_ne_zero ht
  simp only [one_smul] at hspec
  obtain ⟨ε, E, hε, _hE, hnear⟩ := rawHyperbolic_exists_local_analytic_SL_parameter_frame
    (A := fun _ : Fin 0 → ℝ => A.val) (v := 0) (fun _ _ => analyticAt_const) hspec.1 hspec.2
  have h := hnear.self_of_nhds
  exact ⟨⟨E 0, ε, hε, _, _, h.1, h.2.1, h.2.2⟩⟩

/-- Signed arclength in the positive expanding clock on the main axis. -/
def originalFNFootLogSeparation (E : Deck) (u : Fin 2 → ℍ) : ℝ :=
  Real.log (E⁻¹ • u 1).im - Real.log (E⁻¹ • u 0).im

/-- On the actual main axis the absolute signed clock difference is its
genuine hyperbolic distance. -/
theorem originalFNFootLogSeparation_abs_eq_dist
    (A : Deck) (hA : realSLMobius A ≠ 1) (htA : 4 < (Matrix.trace A.val) ^ 2)
    (E : OriginalFNPositiveWordFrame A) (u : Fin 2 → ℍ) (N : Fin 2 → HalfPlaneLine)
    (horth : ∀ s, (hHyperbolicAxis A hA htA).OrthogonalAt (N s) (u s)) :
    |originalFNFootLogSeparation E.frame u| = dist (u 0) (u 1) := by
  have himage := raw_parameter_frame_main_axis_image (E.scalar • A.val) A E.frame
    hA htA E.scalar E.plus E.minus E.scalar_ne_zero rfl (E.minus_pos.trans E.gap) E.minus_pos E.diagonal
  have hre (s : Fin 2) : (E.frame⁻¹ • u s).re = 0 := by
    change E.frame⁻¹ • u s ∈ (HalfPlaneLine.vertical 0).carrier
    rw [← himage]
    exact mem_image_of_mem _ (horth s).1
  calc
    |originalFNFootLogSeparation E.frame u| =
        |Real.log (E.frame⁻¹ • u 0).im - Real.log (E.frame⁻¹ • u 1).im| := abs_sub_comm _ _
    _ = dist (E.frame⁻¹ • u 0) (E.frame⁻¹ • u 1) := by
      simpa only [Real.dist_eq] using (UpperHalfPlane.dist_of_re_eq ((hre 0).trans (hre 1).symm)).symm
    _ = dist (u 0) (u 1) := (hSLIsometry E.frame⁻¹).dist_eq _ _

end LowDimensionalTopology.Geometry.Teichmuller
