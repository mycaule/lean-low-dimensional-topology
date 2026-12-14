module

public import LowDimensionalTopology.Geometry.Teichmuller.TeichmullerTriangleDirections

/-! Metric equality points lie at their prescribed parameter on the actual axis. -/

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

namespace PositiveMarkedTeichmullerMap
variable {m n : MarkedRS X}

abbrev line (F : PositiveMarkedTeichmullerMap m n) : ℝ → TeichSpace X :=
  axisDeformationLine m F.isTeich.initial F.isTeich.initial_ne

theorem line_isometry (F : PositiveMarkedTeichmullerMap m n)
    {g : ℕ} (hg : 1 < g) (hX : HasGenus X g) :
    let := QCBookMetric.metricSpace hg hX
    Isometry F.line := axisDeformationLine_isometry hg hX m F.isTeich.initial F.isTeich.initial_ne

theorem line_zero (F : PositiveMarkedTeichmullerMap m n)
    {g : ℕ} (hg : 1 < g) (hX : HasGenus X g) :
    F.line 0 = (Quot.mk _ m : TeichSpace X) :=
  axisDeformationLine_zero hg hX m F.isTeich.initial F.isTeich.initial_ne

theorem line_endpoint (F : PositiveMarkedTeichmullerMap m n)
    {g : ℕ} (hg : 1 < g) (hX : HasGenus X g) :
    F.line (QCBookMetric.bookDistance (Quot.mk _ m) (Quot.mk _ n)) = (Quot.mk _ n : TeichSpace X) := by
  apply axisDeformationLine_eq_of_axis hg hX m n F.isAxis F.compatible
  rw [F.distance hg hX, Real.exp_log F.factor_pos]

/-- A point between the axis endpoints occurs at its actual distance from the first endpoint. -/
theorem line_eq_of_between (F : PositiveMarkedTeichmullerMap m n)
    {g : ℕ} (hg : 1 < g) (hX : HasGenus X g) (o : MarkedRS X)
    (htriangle : QCBookMetric.bookDistance (Quot.mk _ m) (Quot.mk _ o) +
      QCBookMetric.bookDistance (Quot.mk _ o) (Quot.mk _ n) =
        QCBookMetric.bookDistance (Quot.mk _ m) (Quot.mk _ n)) :
    F.line (QCBookMetric.bookDistance (Quot.mk _ m) (Quot.mk _ o)) = (Quot.mk _ o : TeichSpace X) := by
  by_cases hmo : (Quot.mk _ m : TeichSpace X) = Quot.mk _ o
  · have hd0 : QCBookMetric.bookDistance (Quot.mk _ m) (Quot.mk _ o) = 0 := by
      rw [← hmo]
      exact (QCBookMetric.metricSpace hg hX).dist_self _
    rw [hd0]
    exact (F.line_zero hg hX).trans hmo
  by_cases hno : (Quot.mk _ n : TeichSpace X) = Quot.mk _ o
  · have hd : QCBookMetric.bookDistance (Quot.mk _ m) (Quot.mk _ o) =
        QCBookMetric.bookDistance (Quot.mk _ m) (Quot.mk _ n) :=
      congrArg (fun z : TeichSpace X => QCBookMetric.bookDistance (Quot.mk _ m) z) hno.symm
    rw [hd]
    exact (F.line_endpoint hg hX).trans hno
  obtain ⟨P⟩ := exists_of_ne hg hX m o hmo
  obtain ⟨Q⟩ := exists_of_ne hg hX o n (Ne.symm hno)
  obtain ⟨_, _, d, hd, hdir⟩ := P.product_of_triangle_with hg hX Q F htriangle
  have hscaled := s29_e12_teichMap_smul P.isTeich hd
  rw [← hdir] at hscaled
  have haxis := IsAxisTeichmullerMap.of_teichmuller hscaled
  apply axisDeformationLine_eq_of_axis hg hX m o haxis P.compatible
  rw [P.distance hg hX, Real.exp_log P.factor_pos]
  rfl

/-- A point beyond the second axis endpoint occurs at its actual first-endpoint distance. -/
theorem line_eq_of_beyond (F : PositiveMarkedTeichmullerMap m n)
    {g : ℕ} (hg : 1 < g) (hX : HasGenus X g) (o : MarkedRS X)
    (htriangle : QCBookMetric.bookDistance (Quot.mk _ m) (Quot.mk _ n) +
      QCBookMetric.bookDistance (Quot.mk _ n) (Quot.mk _ o) =
        QCBookMetric.bookDistance (Quot.mk _ m) (Quot.mk _ o)) :
    F.line (QCBookMetric.bookDistance (Quot.mk _ m) (Quot.mk _ o)) = (Quot.mk _ o : TeichSpace X) := by
  by_cases hno : (Quot.mk _ n : TeichSpace X) = Quot.mk _ o
  · have hd : QCBookMetric.bookDistance (Quot.mk _ m) (Quot.mk _ o) =
        QCBookMetric.bookDistance (Quot.mk _ m) (Quot.mk _ n) :=
      congrArg (fun z : TeichSpace X => QCBookMetric.bookDistance (Quot.mk _ m) z) hno.symm
    rw [hd]
    exact (F.line_endpoint hg hX).trans hno
  have hmo : (Quot.mk _ m : TeichSpace X) ≠ Quot.mk _ o := by
    intro heq
    have hd0 : QCBookMetric.bookDistance (Quot.mk _ m) (Quot.mk _ o) = 0 := by
      rw [← heq]
      exact (QCBookMetric.metricSpace hg hX).dist_self _
    have hpos : 0 < QCBookMetric.bookDistance (Quot.mk _ m) (Quot.mk _ n) := by
      rw [F.distance hg hX]
      exact Real.log_pos F.one_lt_factor
    have hnonneg : 0 ≤ QCBookMetric.bookDistance (Quot.mk _ n) (Quot.mk _ o) :=
      Real.sInf_nonneg (QCBookMetric.admissibleLogDilatations_nonneg _ _)
    linarith
  obtain ⟨G⟩ := exists_of_ne hg hX n o hno
  obtain ⟨H⟩ := exists_of_ne hg hX m o hmo
  obtain ⟨_, _, d, hd, hdir⟩ := F.product_of_triangle_with hg hX G H htriangle
  have hscaled := s29_e12_teichMap_smul H.isTeich (inv_pos.mpr hd)
  have hinit : ((d⁻¹ : ℝ) : ℂ) • H.initial = F.initial := by
    rw [hdir, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hd.ne', Complex.ofReal_one, one_smul]
  rw [hinit] at hscaled
  have haxis := IsAxisTeichmullerMap.of_teichmuller hscaled
  apply axisDeformationLine_eq_of_axis hg hX m o haxis H.compatible
  rw [H.distance hg hX, Real.exp_log H.factor_pos]
  rfl

end PositiveMarkedTeichmullerMap
end LowDimensionalTopology.Geometry.Teichmuller
