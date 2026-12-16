module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Similarity
public import LowDimensionalTopology.External.DifferentialGeometry.Geometry.Metric.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# From tensor homotheties to metric similarities

Use the infimum of lengths of all continuously differentiable paths. No
existence of a minimizing curve or geodesic completeness is needed.
-/

@[expose] public section

noncomputable section

open Bundle DifferentialGeometry Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- The given metric space has the length distance of this specific tensor. -/
def LengthMetric (g : SmoothRiemannianMetric I M) : Prop :=
  letI : RiemannianBundle (fun p : M => TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  IsRiemannianManifold I M

section Paths

variable [RiemannianBundle (fun p : M => TangentSpace I p)]
  [RiemannianBundle (fun p : N => TangentSpace I p)]
  (F : M ≃ₘ⟮I, I⟯ N) {r : ℝ}
  (hr : 0 < r)
  (hv : ∀ p (v : TangentSpace I p), ‖mfderiv I I F p v‖ₑ = ENNReal.ofReal r * ‖v‖ₑ)

omit [IsManifold I ∞ M] [IsManifold I ∞ N] in
include hv in
theorem path_scale {x y : M} (γ : Path x y) (hγ : CMDiff 1 γ) :
    (∫⁻ t, ‖mfderiv% (F ∘ γ) t 1‖ₑ) = ENNReal.ofReal r * ∫⁻ t, ‖mfderiv% γ t 1‖ₑ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  rw [mfderiv_comp t (F.mdifferentiable (by simp) _) (hγ.mdifferentiable one_ne_zero t)]
  exact hv _ _

omit [IsManifold I ∞ M] [IsManifold I ∞ N] in
include hr hv in
theorem riemannianEDist_scale (x y : M) :
    riemannianEDist I (F x) (F y) = ENNReal.ofReal r * riemannianEDist I x y := by
  have hr' := (ENNReal.ofReal_pos.mpr hr).ne'
  rw [riemannianEDist_def, riemannianEDist_def]
  simp only [ENNReal.mul_iInf_of_ne hr' ENNReal.ofReal_ne_top]
  apply le_antisymm
  · refine le_iInf fun γ => le_iInf fun hγ => ?_
    have hF : CMDiff 1 F := F.contMDiff.of_le (by simp)
    refine iInf₂_le_of_le (γ.map F.continuous) (hF.comp hγ) ?_
    exact (path_scale F hv γ hγ).le
  · refine le_iInf fun η => le_iInf fun hη => ?_
    let γ : Path x y := ⟨⟨F.symm ∘ η, F.symm.continuous.comp η.continuous⟩,
      by simp, by simp⟩
    have hi : CMDiff 1 F.symm := F.symm.contMDiff.of_le (by simp)
    have hγ : CMDiff 1 γ := hi.comp hη
    have hcomp : F ∘ γ = η := funext fun t => F.apply_symm_apply (η t)
    refine iInf₂_le_of_le γ hγ ?_
    rw [← path_scale F hv γ hγ, hcomp]

end Paths

/-- An identity of Riemannian tensors yields the square-root distance ratio. -/
def tensorSimilarity (g : SmoothRiemannianMetric I M) (g' : SmoothRiemannianMetric I N)
    (hg : LengthMetric g) (hg' : LengthMetric g') (F : M ≃ₘ⟮I, I⟯ N)
    {c : ℝ} (hc : 0 < c)
    (ht : ∀ p (v w : TangentSpace I p),
      g'.inner (F p) (mfderiv I I F p v) (mfderiv I I F p w) = c * g.inner p v w) :
    Similarity M N (Real.sqrt c) where
  equiv := F.toEquiv
  positive := Real.sqrt_pos.mpr hc
  scales x y := by
    let : RiemannianBundle (fun p : M => TangentSpace I p) := ⟨g.toRiemannianMetric⟩
    let : RiemannianBundle (fun p : N => TangentSpace I p) := ⟨g'.toRiemannianMetric⟩
    let : IsRiemannianManifold I M := hg
    let : IsRiemannianManifold I N := hg'
    have hv (p : M) (v : TangentSpace I p) :
        ‖mfderiv I I F p v‖ₑ = ENNReal.ofReal (Real.sqrt c) * ‖v‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner v]
      change ENNReal.ofReal (Real.sqrt (g'.inner _ _ _)) =
        ENNReal.ofReal (Real.sqrt c * Real.sqrt (g.inner p v v))
      rw [ht, Real.sqrt_mul hc.le]
    change dist (F x) (F y) = _
    rw [dist_edist, dist_edist, IsRiemannianManifold.out (I := I), IsRiemannianManifold.out (I := I),
      riemannianEDist_scale F (Real.sqrt_pos.mpr hc) hv, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- In particular a tensor isometry preserves the ordinary distance. -/
theorem isometry_of_tensor (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (hg : LengthMetric g) (hh : LengthMetric h) (F : M ≃ₘ⟮I, I⟯ N)
    (ht : ∀ p v w, h.inner (F p) (mfderiv I I F p v) (mfderiv I I F p w) =
      g.inner p v w) : Isometry F := by
  let f := tensorSimilarity g h hg hh F (one_pos : (0 : ℝ) < 1)
    (fun p v w => (ht p v w).trans (one_mul _).symm)
  apply Isometry.of_dist_eq
  intro x y
  change dist (f.equiv x) (f.equiv y) = dist x y
  rw [f.scales, Real.sqrt_one, one_mul]

end LowDimensionalTopology.Geometry.GeodesicRigidityWP
