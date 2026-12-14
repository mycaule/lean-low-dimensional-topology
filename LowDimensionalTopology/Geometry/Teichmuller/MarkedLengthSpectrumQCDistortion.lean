module

public import LowDimensionalTopology.Geometry.Teichmuller.MarkedLengthSpectrumLowerBound
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalQCMetric
public import LowDimensionalTopology.External.LiZhongQC.Lemmas.UniformizedTeichmuller

/-!
# Distortion of the actual marked lengths in the full-log QC metric

An extremal map between the same two marked targets realizes their original
QC distance. Its marking homotopy sends the same original source loop to
the corresponding target free class. Wolpert's bound therefore has factor
`exp (fromQCDistance R a b)`, with no additional factor of two.

The same inequality and the positive lower bound at one marked point give
a common strict positive lower bound for every original simple-class length
throughout any given QC metric ball. This uses no finite curve selection.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set
open scoped Manifold ContDiff ENNReal

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)

/-- The same original source loop has Wolpert distortion bounded by the
exponential of the actual full-log distance between its two marked targets. -/
theorem markedGeodesicLength_le_exp_distance_mul
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (α : LiZhongQC.Loop X) (a b : TeichmullerSpace.{0, 0} R) :
    markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus α b ≤
      Real.exp (TeichmullerSpace.fromQCDistance R a b) *
        markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus α a := by
  obtain ⟨m, rfl⟩ := Quotient.exists_rep a
  obtain ⟨n, rfl⟩ := Quotient.exists_rep b
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let := m.surface.toRiemannAtlas.toChartedSpace
  let := m.surface.toRiemannAtlas.isManifold
  let := m.surface.t2Space
  let := m.surface.connectedSpace
  let := n.surface.toRiemannAtlas.toChartedSpace
  let := n.surface.toRiemannAtlas.isManifold
  let := n.surface.t2Space
  let := n.surface.connectedSpace
  obtain ⟨f, hext, _hshape, hmark, hd⟩ :=
    LiZhongQC.teichDistance_attained hg (R.hasSourceGenus hgenus) m.toSource n.toSource
  change m.carrier ≃ₜ n.carrier at f
  have hf : LiZhongQC.IsQCRS f := hext.1
  let K := (LiZhongQC.maxDilatationRS f).toReal
  have hK : 0 < K := lt_of_lt_of_le one_pos (LiZhongQC.s29_m_one_le_toReal hf)
  let M := m.geodesicLengthModel R (Nat.succ_le_of_lt hg) hgenus
  let N := n.geodesicLengthModel R (Nat.succ_le_of_lt hg) hgenus
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨Δ, _hΔ, hq⟩ := N.exists_halfPlaneCover_uniformization
  let β : LiZhongQC.Loop m.carrier :=
    ⟨m.markingMap α.1, α.2.map m.markingMap.continuous⟩
  have hlength : LiZhongQC.freeHomotopyLength N.halfPlaneCover
      ⟨f β.1, β.2.map f.continuous⟩ =
        markedLoopLength R (Nat.succ_le_of_lt hg) hgenus α n :=
    LiZhongQC.s30b_fhl_congr _ (LiZhongQC.s30b_fh_of_homotopic hmark α)
  have hW := (LiZhongQC.lemma30_3_wolpert hp hq f
    (LiZhongQC.s29_m_isKQCRS_maxDil hf) β).2
  rw [hlength] at hW
  change markedLoopLength R (Nat.succ_le_of_lt hg) hgenus α n ≤
    ENNReal.ofReal K * markedLoopLength R (Nat.succ_le_of_lt hg) hgenus α m at hW
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (markedLoopLength_ne_top R (Nat.succ_le_of_lt hg) hgenus α m)) hW
  have hfull : TeichmullerSpace.fromQCDistance R
      (TeichmullerSpace.mk m) (TeichmullerSpace.mk n) = Real.log K := by
    have hd' : LiZhongQC.teichDistance
        (TeichmullerSpace.toSource R (TeichmullerSpace.mk m))
        (TeichmullerSpace.toSource R (TeichmullerSpace.mk n)) =
          (1 / 2 : ℝ) * Real.log K := hd
    calc
      TeichmullerSpace.fromQCDistance R (TeichmullerSpace.mk m) (TeichmullerSpace.mk n) =
          2 * LiZhongQC.teichDistance
            (TeichmullerSpace.toSource R (TeichmullerSpace.mk m))
            (TeichmullerSpace.toSource R (TeichmullerSpace.mk n)) :=
        QCBookMetric.bookDistance_eq_two_mul (X := X)
          (TeichmullerSpace.toSource R (TeichmullerSpace.mk m))
          (TeichmullerSpace.toSource R (TeichmullerSpace.mk n))
      _ = 2 * ((1 / 2 : ℝ) * Real.log K) := congrArg (fun d : ℝ => 2 * d) hd'
      _ = Real.log K := by ring
  have hexp : Real.exp (TeichmullerSpace.fromQCDistance R
      (TeichmullerSpace.mk m) (TeichmullerSpace.mk n)) = K := by
    rw [hfull, Real.exp_log hK]
  change (markedLoopLength R (Nat.succ_le_of_lt hg) hgenus α n).toReal ≤
    Real.exp (TeichmullerSpace.fromQCDistance R
      (TeichmullerSpace.mk m) (TeichmullerSpace.mk n)) *
        (markedLoopLength R (Nat.succ_le_of_lt hg) hgenus α m).toReal
  rw [hexp]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK.le] using hreal

/-- Every coordinate retains the same original unoriented simple free class
when compared at two actual marked points. -/
theorem markedLengthSpectrum_le_exp_distance_mul
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (a b : TeichmullerSpace.{0, 0} R) (c : EssentialSimpleFreeClass X) :
    (markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus b c : ℝ) ≤
      Real.exp (TeichmullerSpace.fromQCDistance R a b) *
        (markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus a c : ℝ) := by
  obtain ⟨d, rfl⟩ := Quotient.exists_rep c
  exact markedGeodesicLength_le_exp_distance_mul R hg hgenus
    (circleRepresentativeLoop d.1) a b

/-- A full-log QC metric ball has a strict positive lower bound shared by
every actual original essential simple free-class length at all its points. -/
theorem markedLengthSpectrum_uniformly_pos_of_distance_le
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (a : TeichmullerSpace.{0, 0} R) (r : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : TeichmullerSpace.{0, 0} R,
      TeichmullerSpace.fromQCDistance R a b ≤ r →
      ∀ c : EssentialSimpleFreeClass X,
        δ < (markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus b c : ℝ) := by
  let : MetricSpace (TeichmullerSpace.{0, 0} R) :=
    TeichmullerSpace.qcMetricSpace R hg hgenus
  obtain ⟨ε, hε, hεbound⟩ :=
    markedLengthSpectrum_uniformly_pos R (Nat.succ_le_of_lt hg) hgenus a
  have hpos : 0 < ε / Real.exp r := div_pos hε (Real.exp_pos r)
  refine ⟨(ε / Real.exp r) / 2, half_pos hpos, ?_⟩
  intro b hb c
  have hsymm : TeichmullerSpace.fromQCDistance R b a =
      TeichmullerSpace.fromQCDistance R a b := dist_comm b a
  have hW := markedLengthSpectrum_le_exp_distance_mul R hg hgenus b a c
  rw [hsymm] at hW
  have hupper : (markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus a c : ℝ) ≤
      Real.exp r * (markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus b c : ℝ) :=
    hW.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb)
      (markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus b c).property.le)
  have hbound : ε / Real.exp r ≤
      (markedLengthSpectrum R (Nat.succ_le_of_lt hg) hgenus b c : ℝ) := by
    apply (div_le_iff₀ (Real.exp_pos r)).2
    simpa only [mul_comm] using (hεbound c).trans hupper
  exact (half_lt_self hpos).trans_le hbound

end LowDimensionalTopology.Geometry.Teichmuller
