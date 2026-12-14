module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeOnCutCrossingPeriodData
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.CoveredLoops
public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.EquivariantAxisUniqueness
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.Closed

/-! The actual positive full unit period fixes the original matrix length. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace LowDimensionalTopology.Geometry.Surfaces.NativeOnCutCrossingPeriodData
open Hyperbolic
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

theorem source_hyperbolic_and_length
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {p : ℍ → X} {Γ : Subgroup Deck} {Z : Set X} {b : LiZhongQC.Loop X} {T : ℝ} {n : ℕ}
    (d : NativeOnCutCrossingPeriodData p Γ Z b T n)
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p) :
    ∃ (_hD : realSLMobius d.deck ≠ 1) (_htD : 4 < (Matrix.trace d.deck.val) ^ 2),
      LiZhongQC.translationLength d.deck = T := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.compactSpace
  have hnoncentral : d.deck ≠ 1 ∧ d.deck ≠ -1 := by
    constructor <;> intro h
    all_goals
      have heq := d.equivariance 0
      rw [zero_add, h] at heq
      simp only [one_smul, LiZhongQC.s27g_neg_one_smul] at heq
      exact (ne_of_gt d.period_pos) (d.geodesic.1.injective heq)
  have hh : LiZhongQC.IsHyperbolic d.deck :=
    LiZhongQC.s27f_hyp hp d.deck_mem hnoncentral.1 hnoncentral.2
  have htD : 4 < (Matrix.trace d.deck.val) ^ 2 := by
    have h : 2 < |Matrix.trace d.deck.val| := by
      simpa only [LiZhongQC.IsHyperbolic, LiZhongQC.slTrace, Matrix.trace_fin_two] using hh
    nlinarith [sq_abs (Matrix.trace d.deck.val)]
  have hD : realSLMobius d.deck ≠ 1 := by
    intro h
    have he := hSL_trace_sq_of_projection_one d.deck h
    linarith
  refine ⟨hD, htD, ?_⟩
  rw [liZhong_translationLength_eq_native d.deck hh]
  have h := (equivariant_hGeodesic_axis_and_period d.deck hD htD d.geodesic T d.equivariance).2
  simpa only [abs_of_pos d.period_pos] using h.symm

end LowDimensionalTopology.Geometry.Surfaces.NativeOnCutCrossingPeriodData
