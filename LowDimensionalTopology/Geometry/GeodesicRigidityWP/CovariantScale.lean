module

public import LowDimensionalTopology.External.DifferentialGeometry.Geometry.Connection.LeviCivita.Basic

/-!
# Levi–Civita compatibility under constant rescaling
-/

@[expose] public section
noncomputable section

open Bundle DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
theorem differential_scale {f : M → ℝ} {p : M} (hf : MDifferentiableAt I 𝓘(ℝ) f p)
    (c : ℝ) (v : TangentSpace I p) :
    mvfderiv I (fun x => c * f x) p v = c * mvfderiv I f p v := by
  have hd := _root_.mvfderiv_mul (mdifferentiableAt_const (c := c)) hf
  rw [mvfderiv_const, smul_zero, add_zero] at hd
  exact congrArg (fun L : TangentSpace I p →L[ℝ] ℝ => L v) hd

/-- The same torsion-free connection is compatible with a constant multiple
of the metric. This compares two given smooth positive definite tensors. -/
theorem compatible_scale [FiniteDimensional ℝ E] [CompleteSpace E]
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {g h : SmoothRiemannianMetric I M} (hg : IsLeviCivita cov g) {c : ℝ}
    (he : ∀ p v w, h.inner p v w = c * g.inner p v w) : IsLeviCivita cov h := by
  refine ⟨?_, hg.2⟩
  intro X Y p hX hY hp v
  have hd : MDiffAt (fun q : M => g.inner q (X q) (Y q)) p := by
    have htotal : MDifferentiableAt I (I.prod 𝓘(ℝ, ℝ))
        (fun q : M => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q (g.inner q (X q) (Y q))) p :=
      MDifferentiableAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E)
        (g.contMDiff.mdifferentiableAt (by simp)) hX hY
    rw [mdifferentiableAt_totalSpace] at htotal
    exact htotal.2
  have hh : (fun q => h.inner q (X q) (Y q)) = (fun q => c * g.inner q (X q) (Y q)) :=
    funext fun q => he q _ _
  change mvfderiv I (fun q => h.inner q (X q) (Y q)) p v = _
  rw [hh, differential_scale hd, (metricCompatible_of_isLeviCivita hg).mvfderiv_inner v hX hY, mul_add]
  rw [he p (cov X p v) (Y p), he p (X p) (cov Y p v)]

end LowDimensionalTopology.Geometry.GeodesicRigidityWP
