module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalTeichmullerLineExistence

/-! Positive actual extremal maps between distinct marked classes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC
universe u
variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

structure PositiveMarkedTeichmullerMap (m n : MarkedRS X) where
  map : m.X.carrier ≃ₜ n.X.carrier
  initial : m.X.carrier → ℂ → ℂ
  terminal : n.X.carrier → ℂ → ℂ
  parameter : ℝ
  isTeich : IsTeichmullerMap map initial terminal parameter
  parameter_pos : 0 < parameter
  compatible : ContinuousMap.Homotopic
    ((m.marking.trans map : X ≃ₜ n.X.carrier) : C(X, n.X.carrier))
    (n.marking : C(X, n.X.carrier))

namespace PositiveMarkedTeichmullerMap
variable {m n : MarkedRS X}

def factor (F : PositiveMarkedTeichmullerMap m n) : ℝ :=
  (1 + F.parameter) / (1 - F.parameter)

theorem factor_pos (F : PositiveMarkedTeichmullerMap m n) : 0 < F.factor :=
  div_pos (by linarith [F.parameter_pos]) (by linarith [F.isTeich.k_lt_one])

theorem one_le_factor (F : PositiveMarkedTeichmullerMap m n) : 1 ≤ F.factor :=
  s26u_one_le_K F.isTeich.k_nonneg F.isTeich.k_lt_one

theorem one_lt_factor (F : PositiveMarkedTeichmullerMap m n) : 1 < F.factor := by
  apply (lt_div_iff₀ (sub_pos.mpr F.isTeich.k_lt_one)).mpr
  linarith [F.parameter_pos]

theorem maxDilatation (F : PositiveMarkedTeichmullerMap m n) :
    maxDilatationRS F.map = ENNReal.ofReal F.factor :=
  (teichmullerMap_beltrami F.isTeich).2

theorem isAxis (F : PositiveMarkedTeichmullerMap m n) :
    IsAxisTeichmullerMap F.map F.initial F.terminal F.factor :=
  IsAxisTeichmullerMap.of_teichmuller F.isTeich

variable [T2Space X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X] [CompactSpace X]

theorem distance (F : PositiveMarkedTeichmullerMap m n) {g : ℕ}
    (hg : 1 < g) (hX : HasGenus X g) :
    QCBookMetric.bookDistance (Quot.mk _ m) (Quot.mk _ n) = Real.log F.factor :=
  (bookDistance_eq_abs_log_of_axis hg hX m n F.map F.isAxis F.compatible).trans
    (abs_of_nonneg (Real.log_nonneg F.one_le_factor))

theorem exists_of_ne {g : ℕ} (hg : 1 < g) (hX : HasGenus X g)
    (m n : MarkedRS X) (hne : (Quot.mk _ m : TeichSpace X) ≠ Quot.mk _ n) :
    Nonempty (PositiveMarkedTeichmullerMap m n) := by
  obtain ⟨f, _, hshape, hhom, _⟩ := teichDistance_attained hg hX m n
  rcases hshape with hbi | ⟨q, r, k, hf⟩
  · exact False.elim (hne (Quot.sound ⟨f, hbi, hhom⟩))
  · have hk : 0 < k := by
      by_contra hk0
      have hkzero : k = 0 := le_antisymm (le_of_not_gt hk0) hf.k_nonneg
      have hd := bookDistance_eq_abs_log_of_axis hg hX m n f
        (IsAxisTeichmullerMap.of_teichmuller hf) hhom
      have hd0 : QCBookMetric.bookDistance (Quot.mk _ m) (Quot.mk _ n) = 0 := by
        simpa only [hkzero, add_zero, sub_zero, div_one, Real.log_one, abs_zero] using hd
      exact hne ((QCBookMetric.metricSpace hg hX).eq_of_dist_eq_zero hd0)
    exact ⟨⟨f, q, r, k, hf, hk, hhom⟩⟩

end PositiveMarkedTeichmullerMap
end LowDimensionalTopology.Geometry.Teichmuller
