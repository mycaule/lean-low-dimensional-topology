/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.ContinuousInterpolationFixedSets
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp

/-! Unique points at the prescribed two endpoint distances vary jointly
continuously in a proper metric space. Compact balls supply convergent
subsequences; the distance equations identify every possible cluster point. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Metric Topology

namespace LowDimensionalTopology.Geometry.Auxiliary
open Teichmuller

universe u
variable {Y : Type u} [MetricSpace Y]

/-- The actual distance equations for the point at fraction `t`. -/
def MetricInterpolationPoint (x y z : Y) (t : unitInterval) : Prop :=
  dist x z = (t : ℝ) * dist x y ∧ dist z y = (1 - (t : ℝ)) * dist x y

/-- Existence and uniqueness include coincident endpoints and `t=0,1`. -/
def UniqueMetricInterpolation (Y : Type u) [MetricSpace Y] : Prop :=
  ∀ x y : Y, ∀ t : unitInterval, ∃! z : Y, MetricInterpolationPoint x y z t

namespace UniqueMetricInterpolation

def point (h : UniqueMetricInterpolation Y) (x y : Y) (t : unitInterval) : Y :=
  (h x y t).choose

theorem point_spec (h : UniqueMetricInterpolation Y) (x y : Y) (t : unitInterval) :
    MetricInterpolationPoint x y (h.point x y t) t := (h x y t).choose_spec.1

theorem point_unique (h : UniqueMetricInterpolation Y) {x y z : Y} {t : unitInterval}
    (hz : MetricInterpolationPoint x y z t) : z = h.point x y t :=
  (h x y t).choose_spec.2 z hz

theorem point_zero (h : UniqueMetricInterpolation Y) (x y : Y) : h.point x y 0 = x := by
  have hz := (h.point_spec x y 0).1
  have hz0 : dist x (h.point x y 0) = 0 := by simpa using hz
  exact (dist_eq_zero.mp hz0).symm

theorem point_one (h : UniqueMetricInterpolation Y) (x y : Y) : h.point x y 1 = y := by
  have hz := (h.point_spec x y 1).2
  have hz0 : dist (h.point x y 1) y = 0 := by simpa using hz
  exact dist_eq_zero.mp hz0

/-- Properness and uniqueness prove joint continuity; no continuity of a
previously chosen family of lines is assumed. -/
theorem continuous_point [ProperSpace Y] (h : UniqueMetricInterpolation Y) :
    Continuous (fun p : unitInterval × (Y × Y) => h.point p.2.1 p.2.2 p.1) := by
  rw [continuous_iff_seqContinuous]
  intro s p hs
  let F := fun p : unitInterval × (Y × Y) => h.point p.2.1 p.2.2 p.1
  have hbound : ∀ᶠ n in atTop,
      F (s n) ∈ closedBall p.2.1 (dist p.2.1 p.2.2 + 1) := by
    have hc : Continuous (fun z : unitInterval × (Y × Y) =>
        dist p.2.1 z.2.1 + dist z.2.1 z.2.2) := by fun_prop
    have ht := (hc.tendsto p).comp hs
    have hb : ∀ᶠ n in atTop,
        dist p.2.1 (s n).2.1 + dist (s n).2.1 (s n).2.2 <
          dist p.2.1 p.2.2 + 1 := by
      apply (tendsto_order.mp ht).2
      simp
    filter_upwards [hb] with n hn
    apply mem_closedBall.mpr
    rw [dist_comm]
    calc
      dist p.2.1 (F (s n)) ≤ dist p.2.1 (s n).2.1 +
          dist (s n).2.1 (F (s n)) := dist_triangle _ _ _
      _ = dist p.2.1 (s n).2.1 +
          ((s n).1 : ℝ) * dist (s n).2.1 (s n).2.2 := by
            rw [(h.point_spec _ _ _).1]
      _ ≤ dist p.2.1 (s n).2.1 + dist (s n).2.1 (s n).2.2 :=
        by nlinarith [(s n).1.property.2, dist_nonneg (x := (s n).2.1) (y := (s n).2.2)]
      _ ≤ dist p.2.1 p.2.2 + 1 := hn.le
  apply (isCompact_closedBall p.2.1 (dist p.2.1 p.2.2 + 1)).tendsto_nhds_of_unique_mapClusterPt
    hbound
  intro z _ hz
  obtain ⟨φ, hφ, hzφ⟩ := hz.tendsto_subseq
  have hsφ := hs.comp hφ.tendsto_atTop
  have hx : Tendsto (fun n => (s (φ n)).2.1) atTop (𝓝 p.2.1) :=
    (continuous_fst.comp continuous_snd).tendsto p |>.comp hsφ
  have hy : Tendsto (fun n => (s (φ n)).2.2) atTop (𝓝 p.2.2) :=
    (continuous_snd.comp continuous_snd).tendsto p |>.comp hsφ
  have ht : Tendsto (fun n => ((s (φ n)).1 : ℝ)) atTop (𝓝 (p.1 : ℝ)) :=
    (continuous_subtype_val.comp continuous_fst).tendsto p |>.comp hsφ
  apply h.point_unique
  constructor
  · exact tendsto_nhds_unique (hx.dist hzφ)
      ((ht.mul (hx.dist hy)).congr (fun n => (h.point_spec _ _ _).1.symm))
  · exact tendsto_nhds_unique (hzφ.dist hy)
      (((tendsto_const_nhds.sub ht).mul (hx.dist hy)).congr
        (fun n => (h.point_spec _ _ _).2.symm))

/-- The canonical interpolation supplied by the original metric. -/
def interpolation [ProperSpace Y] (h : UniqueMetricInterpolation Y) :
    ContinuousInterpolation Y where
  interpolate := h.point
  continuous_interpolate := h.continuous_point
  at_zero := h.point_zero
  at_one := h.point_one

/-- Every isometry preserves the unique distance interpolation. -/
theorem equivariant [ProperSpace Y] (h : UniqueMetricInterpolation Y)
    (f : Y ≃ₜ Y) (hf : Isometry f) : (h.interpolation).Equivariant f := by
  intro x y t
  apply h.point_unique
  have hz := h.point_spec x y t
  constructor
  · rw [hf.dist_eq, hf.dist_eq]
    exact hz.1
  · rw [hf.dist_eq, hf.dist_eq]
    exact hz.2

end UniqueMetricInterpolation
end LowDimensionalTopology.Geometry.Auxiliary
