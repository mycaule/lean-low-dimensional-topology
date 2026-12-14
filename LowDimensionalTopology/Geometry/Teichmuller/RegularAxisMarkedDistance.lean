module

public import LowDimensionalTopology.Geometry.Teichmuller.RegularAxisConformalComparison
public import LowDimensionalTopology.Geometry.Teichmuller.AxisTeichmullerDistances

/-! The regular affine law already computes the original marked distance. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC
universe u
variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  [T2Space X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X] [CompactSpace X]

/-- A homeomorphism with the actual affine natural-coordinate law on the
regular locus computes the full original metric, including all quadratic zeros. -/
theorem bookDistance_eq_abs_log_of_regular_axis
    {g : ℕ} (hg : 1 < g) (hX : HasGenus X g)
    (m n : MarkedRS X) (f : m.X.carrier ≃ₜ n.X.carrier)
    {q : m.X.carrier → ℂ → ℂ} {r : n.X.carrier → ℂ → ℂ} {K : ℝ}
    (hq : IsHolQuadDiff q) (hqne : q ≠ 0) (hr : IsHolQuadDiff r) (hrne : r ≠ 0)
    (hK : 0 < K) (hf : HasRegularAxisCharts f q r K)
    (hhom : ContinuousMap.Homotopic
      ((m.marking.trans f : X ≃ₜ n.X.carrier) : C(X, n.X.carrier))
      (n.marking : C(X, n.X.carrier))) :
    QCBookMetric.bookDistance (Quot.mk _ m) (Quot.mk _ n) = |Real.log K| := by
  obtain ⟨T, E, v, hE⟩ := exists_axisDeformation hq hqne hK
  let C := E.symm.trans f
  have hC : IsBiholomorphic C :=
    hE.regularCharts.comparison_biholomorphic hf hE.terminal hE.terminal_ne hr hrne
  let nE : MarkedRS X :=
    { X := T
      marking := m.marking.trans E
      qc := s28q_isQCRS_trans m.qc hE.qc }
  have hmark : nE.marking.trans C = m.marking.trans f := by
    ext x
    exact congrArg f (E.symm_apply_apply (m.marking x))
  have hclass : (Quot.mk _ nE : TeichSpace X) = Quot.mk _ n := by
    apply Quot.sound
    refine ⟨C, hC, ?_⟩
    change ContinuousMap.Homotopic
      ((nE.marking.trans C : X ≃ₜ n.X.carrier) : C(X, n.X.carrier))
      (n.marking : C(X, n.X.carrier))
    rw [hmark]
    exact hhom
  rw [← hclass]
  exact bookDistance_eq_abs_log_of_axis hg hX m nE E hE
    (ContinuousMap.Homotopic.refl (nE.marking : C(X, T.carrier)))

end LowDimensionalTopology.Geometry.Teichmuller
