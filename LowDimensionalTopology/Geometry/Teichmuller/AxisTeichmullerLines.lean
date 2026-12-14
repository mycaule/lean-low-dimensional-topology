module

public import LowDimensionalTopology.Geometry.Teichmuller.AxisTeichmullerDistances

/-! Complete metric lines made from actual quadratic-differential deformations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC
universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The actual target, map and terminal differential of one signed deformation. -/
structure AxisDeformationData (q : X → ℂ → ℂ) (K : ℝ) where
  target : ClosedRS.{u}
  map : X ≃ₜ target.carrier
  terminal : target.carrier → ℂ → ℂ
  isAxis : IsAxisTeichmullerMap map q terminal K

section Existence
variable [T2Space X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X] [CompactSpace X]

/-- Choose actual surfaces and homeomorphisms for every positive factor. -/
def axisDeformationData {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) (hqne : q ≠ 0)
    {K : ℝ} (hK : 0 < K) : AxisDeformationData q K :=
  let hex := exists_axisDeformation hq hqne hK
  { target := hex.choose
    map := hex.choose_spec.choose
    terminal := hex.choose_spec.choose_spec.choose
    isAxis := hex.choose_spec.choose_spec.choose_spec }

end Existence

/-- Compose an original marking with the actual deformation map. -/
abbrev AxisDeformationData.marked [IsManifold 𝓘(ℂ) ω X] (m : MarkedRS X)
    {q : m.X.carrier → ℂ → ℂ} {K : ℝ} (D : AxisDeformationData q K) : MarkedRS X :=
  { X := D.target
    marking := m.marking.trans D.map
    qc := by
      obtain ⟨Km, hKm⟩ := m.qc
      obtain ⟨KD, hKD⟩ := D.isAxis.qc
      exact ⟨Km * KD, (eq23_4 hKm hKD).1⟩ }

variable [T2Space X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X] [CompactSpace X]

/-- A complete line of actual marked surfaces with factor `exp t`. -/
def axisDeformationLine (m : MarkedRS X) {q : m.X.carrier → ℂ → ℂ}
    (hq : IsHolQuadDiff q) (hqne : q ≠ 0) (t : ℝ) : TeichSpace X :=
  Quot.mk _ ((axisDeformationData hq hqne (Real.exp_pos t)).marked m)

theorem axisDeformationData_pair_distance {g : ℕ} (hg : 1 < g) (hX : HasGenus X g)
    (m : MarkedRS X) {q : m.X.carrier → ℂ → ℂ} {K L : ℝ}
    (D : AxisDeformationData q K) (E : AxisDeformationData q L) :
    QCBookMetric.bookDistance (Quot.mk _ (D.marked m)) (Quot.mk _ (E.marked m)) =
      |Real.log (L * K⁻¹)| := by
  have hmap := D.isAxis.symm.trans E.isAxis
  refine bookDistance_eq_abs_log_of_axis hg hX (D.marked m) (E.marked m)
    (D.map.symm.trans E.map) hmap ?_
  have heq : (((D.marked m).marking.trans (D.map.symm.trans E.map) : X ≃ₜ E.target.carrier) :
      C(X, E.target.carrier)) = ((E.marked m).marking : C(X, E.target.carrier)) := by
    ext x
    change E.map (D.map.symm (D.map (m.marking x))) = E.map (m.marking x)
    rw [D.map.symm_apply_apply]
  rw [heq]

/-- Every pair of points of the constructed full line has its exact full-log distance. -/
theorem axisDeformationLine_distance {g : ℕ} (hg : 1 < g) (hX : HasGenus X g)
    (m : MarkedRS X) {q : m.X.carrier → ℂ → ℂ}
    (hq : IsHolQuadDiff q) (hqne : q ≠ 0) (s t : ℝ) :
    QCBookMetric.bookDistance (axisDeformationLine m hq hqne s)
      (axisDeformationLine m hq hqne t) = |s - t| := by
  have hd := axisDeformationData_pair_distance hg hX m
    (axisDeformationData hq hqne (Real.exp_pos s))
    (axisDeformationData hq hqne (Real.exp_pos t))
  simpa only [axisDeformationLine, Real.log_mul (Real.exp_ne_zero t)
    (inv_ne_zero (Real.exp_ne_zero s)), Real.log_inv, Real.log_exp,
    ← sub_eq_add_neg, abs_sub_comm t s] using hd

theorem axisDeformationLine_isometry {g : ℕ} (hg : 1 < g) (hX : HasGenus X g)
    (m : MarkedRS X) {q : m.X.carrier → ℂ → ℂ}
    (hq : IsHolQuadDiff q) (hqne : q ≠ 0) :
    let := QCBookMetric.metricSpace hg hX
    Isometry (axisDeformationLine m hq hqne) := by
  let := QCBookMetric.metricSpace hg hX
  apply Isometry.of_dist_eq
  intro s t
  exact (axisDeformationLine_distance hg hX m hq hqne s t).trans (Real.dist_eq s t).symm

theorem axisDeformationLine_zero {g : ℕ} (hg : 1 < g) (hX : HasGenus X g)
    (m : MarkedRS X) {q : m.X.carrier → ℂ → ℂ}
    (hq : IsHolQuadDiff q) (hqne : q ≠ 0) :
    axisDeformationLine m hq hqne 0 = (Quot.mk _ m : TeichSpace X) := by
  let D := axisDeformationData hq hqne (Real.exp_pos (0 : ℝ))
  have hhom : ContinuousMap.Homotopic
      ((m.marking.trans D.map : X ≃ₜ D.target.carrier) : C(X, D.target.carrier))
      ((D.marked m).marking : C(X, D.target.carrier)) := ContinuousMap.Homotopic.refl _
  have hd := bookDistance_eq_abs_log_of_axis hg hX m (D.marked m) D.map D.isAxis hhom
  have hd0 : QCBookMetric.bookDistance (Quot.mk _ m : TeichSpace X)
      (axisDeformationLine m hq hqne 0) = 0 := by
    simpa only [axisDeformationLine, D, Real.exp_zero, Real.log_one, abs_zero] using hd
  exact ((QCBookMetric.metricSpace hg hX).eq_of_dist_eq_zero hd0).symm

/-- Any given compatible map on the same initial axis occurs on this full line. -/
theorem axisDeformationLine_eq_of_axis {g : ℕ} (hg : 1 < g) (hX : HasGenus X g)
    (m n : MarkedRS X) {q : m.X.carrier → ℂ → ℂ} {r : n.X.carrier → ℂ → ℂ}
    {K : ℝ} {f : m.X.carrier ≃ₜ n.X.carrier}
    (hf : IsAxisTeichmullerMap f q r K)
    (hhom : ContinuousMap.Homotopic ((m.marking.trans f : X ≃ₜ n.X.carrier) : C(X, n.X.carrier))
      (n.marking : C(X, n.X.carrier))) (t : ℝ) (ht : Real.exp t = K) :
    axisDeformationLine m hf.initial hf.initial_ne t = (Quot.mk _ n : TeichSpace X) := by
  let D := axisDeformationData hf.initial hf.initial_ne (Real.exp_pos t)
  have hmap := hf.symm.trans D.isAxis
  have hback := s29_m_homotopic_symm hhom
  have hmark : ContinuousMap.Homotopic
      ((n.marking.trans (f.symm.trans D.map) : X ≃ₜ D.target.carrier) : C(X, D.target.carrier))
      ((D.marked m).marking : C(X, D.target.carrier)) := by
    have hh := (ContinuousMap.Homotopic.refl (D.map : C(m.X.carrier, D.target.carrier))).comp hback
    simpa only [coe_homeomorph_trans, ContinuousMap.comp_assoc] using hh
  have hd := bookDistance_eq_abs_log_of_axis hg hX n (D.marked m) (f.symm.trans D.map) hmap hmark
  have hd0 : QCBookMetric.bookDistance (Quot.mk _ n : TeichSpace X)
      (axisDeformationLine m hf.initial hf.initial_ne t) = 0 := by
    simpa only [axisDeformationLine, D, ht, mul_inv_cancel₀ hf.factor_pos.ne',
      Real.log_one, abs_zero] using hd
  exact ((QCBookMetric.metricSpace hg hX).eq_of_dist_eq_zero hd0).symm

end LowDimensionalTopology.Geometry.Teichmuller
