module

public import LowDimensionalTopology.Geometry.Teichmuller.AxisTeichmullerLines
public import LowDimensionalTopology.Geometry.Teichmuller.NativeComplexMinimizers
public import Mathlib.Topology.MetricSpace.Isometry

/-! Any two distinct original QC marked classes lie on a complete full-log metric line. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC
universe u
variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  [T2Space X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X] [CompactSpace X]

/-- The original full-log Teichmüller metric has complete lines through every pair. -/
theorem exists_isometric_teichmullerLine {g : ℕ} (hg : 1 < g) (hX : HasGenus X g) :
    let := QCBookMetric.metricSpace hg hX
    ∀ p q : TeichSpace X, p ≠ q → ∃ ℓ : ℝ → TeichSpace X,
      Isometry ℓ ∧ ℓ 0 = p ∧ ℓ (dist p q) = q := by
  let := QCBookMetric.metricSpace hg hX
  dsimp only
  intro p q hpq
  obtain ⟨m, rfl⟩ := Quot.exists_rep p
  obtain ⟨n, rfl⟩ := Quot.exists_rep q
  obtain ⟨f, _, hshape, hhom, _⟩ := teichDistance_attained hg hX m n
  rcases hshape with hbi | ⟨φ, ψ, k, hf⟩
  · exact False.elim (hpq (Quot.sound ⟨f, hbi, hhom⟩))
  · let haxis := IsAxisTeichmullerMap.of_teichmuller hf
    let ℓ := axisDeformationLine m hf.initial hf.initial_ne
    refine ⟨ℓ, axisDeformationLine_isometry hg hX m hf.initial hf.initial_ne,
      axisDeformationLine_zero hg hX m hf.initial hf.initial_ne, ?_⟩
    have hK : 1 ≤ (1 + k) / (1 - k) := s26u_one_le_K hf.k_nonneg hf.k_lt_one
    have hd : QCBookMetric.bookDistance (Quot.mk _ m : TeichSpace X) (Quot.mk _ n) =
        Real.log ((1 + k) / (1 - k)) := by
      exact (bookDistance_eq_abs_log_of_axis hg hX m n f haxis hhom).trans
        (abs_of_nonneg (Real.log_nonneg hK))
    apply axisDeformationLine_eq_of_axis hg hX m n haxis hhom
    change Real.exp (QCBookMetric.bookDistance _ _) = _
    rw [hd, Real.exp_log haxis.factor_pos]

omit [ChartedSpace ℂ X] [T2Space X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X] [CompactSpace X] in
/-- Existence of entire Teichmüller lines on the original surface and actual QC quotient. -/
theorem originalTeichmullerStraightLine_exists
    (R : Surfaces.ClosedRiemannSurface X) {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    letI := R.t2Space
    letI := R.connectedSpace
    letI := R.compactSpace
    letI := QCBookMetric.metricSpace hg (R.hasSourceGenus hgenus)
    ∀ p q : TeichSpace X, p ≠ q → ∃ ℓ : ℝ → TeichSpace X,
      Isometry ℓ ∧ ℓ 0 = p ∧ ℓ (dist p q) = q := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  exact exists_isometric_teichmullerLine hg (R.hasSourceGenus hgenus)

end LowDimensionalTopology.Geometry.Teichmuller
