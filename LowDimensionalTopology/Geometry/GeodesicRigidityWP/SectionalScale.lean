module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.CovariantScale
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.AffineRigidity
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.Pullback
public import Mathlib.Tactic.Ring

/-!
# Sectional curvature under a homothety

First identify the two connections on smooth sections by uniqueness. This
suffices for curvature, even though a bundled connection also has values on
arbitrary nonsmooth functions. Then use naturality for the metric pullback.
-/

@[expose] public section
noncomputable section

open Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP

open Kahler.MetricGeometry

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

/-- Constant rescaling preserves the vector-valued curvature operator. -/
theorem riemannAt_scale {g h : SmoothRiemannianMetric I M} {c : ℝ}
    (he : ∀ p v w, h.inner p v w = c * g.inner p v w)
    (p : M) (x y z : TangentSpace I p) :
    riemannAt h p x y z = riemannAt g p x y z := by
  have hg : IsLeviCivita (metricCov g) h :=
    compatible_scale (leviCivitaConnectionOfMetric_isLeviCivita g) he
  have hh : IsLeviCivita (metricCov h) h := leviCivitaConnectionOfMetric_isLeviCivita h
  have agree (Y : (q : M) → TangentSpace I q) (hY : CMDiff ∞ (T% Y))
      (X : (q : M) → TangentSpace I q) :
      covariantAlong (metricCov h) X Y = covariantAlong (metricCov g) X Y := by
    funext q
    exact leviCivita_apply_eq_of_smooth_direction hh hg Y
      (hY.mdifferentiable (by simp) q) (X q)
  obtain ⟨X, hx⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) p x
  obtain ⟨Y, hy⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) p y
  obtain ⟨Z, hz⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) p z
  have hs (U : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
      CMDiff ∞ (T% (covariantAlong (metricCov g) U Z)) :=
    fun q => CovariantDerivative.cov_smooth_apply_contMDiffAt (metricCov g) (metricCov_smooth g) U Z q
  rw [← hx, ← hy, ← hz, riemannAt_apply_smooth, riemannAt_apply_smooth]
  unfold curvatureOnFields
  simp only [agree _ Z.contMDiff, agree _ (hs X), agree _ (hs Y)]

/-- Sectional curvature is divided by the tensor factor. -/
theorem sectional_scale (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (F : M ≃ₘ⟮I, I⟯ N) {c : ℝ} (hc : 0 < c)
    (he : ∀ p v w, h.inner (F p) (mfderiv I I F p v) (mfderiv I I F p w) = c * g.inner p v w)
    (p : M) (x y : TangentSpace I p) :
    sectionalCurvatureAt h (F p) (mfderiv I I F p x) (mfderiv I I F p y) =
      sectionalCurvatureAt g p x y / c := by
  have hp := (pullback_homothety_iff g h F c).mpr he
  unfold sectionalCurvatureAt
  rw [← riemannAt_pullback, riemannAt_scale hp, he, he, he, he]
  have hd : c * g.inner p x x * (c * g.inner p y y) - (c * g.inner p x y) ^ 2 =
      c * (c * (g.inner p x x * g.inner p y y - (g.inner p x y) ^ 2)) := by ring
  rw [hd, mul_div_mul_left _ _ hc.ne', div_mul_eq_div_div, div_right_comm]

end LowDimensionalTopology.Geometry.GeodesicRigidityWP
