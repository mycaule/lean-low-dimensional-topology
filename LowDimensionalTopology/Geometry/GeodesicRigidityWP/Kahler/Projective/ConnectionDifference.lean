module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Projective.PureTrace
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

@[expose] public section
/-!
# The pure trace lemma for actual affine connections

The difference below is mathlib's tensorial difference of covariant derivatives,
with its arguments reordered to the usual direction/section convention.
Diagonal collinearity still has to be obtained from geodesic preservation.
-/

noncomputable section

open Bundle FiberBundle
open scoped Manifold

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Projective

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- The genuine connection difference `∇hat_X Y - ∇_X Y`, as a bilinear map
on one tangent space. Its dependence only on tangent values is proved by
mathlib's tensoriality construction. -/
def connectionDifference
    (covHat cov : CovariantDerivative I E (fun p : M => TangentSpace I p)) (p : M) :
    TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ] TangentSpace I p :=
  (covHat.difference cov p).toLinearMap₁₂.flip

theorem connectionDifference_apply
    (covHat cov : CovariantDerivative I E (fun p : M => TangentSpace I p))
    {X Y : (p : M) → TangentSpace I p} {p : M} (hY : MDiffAt (T% Y) p) :
    connectionDifference covHat cov p (X p) (Y p) =
      covHat Y p (X p) - cov Y p (X p) := by
  change (covHat.difference cov p) (Y p) (X p) = _
  change (covHat.isCovariantDerivativeOnUniv.difference
    cov.isCovariantDerivativeOnUniv p (Y p)) (X p) = _
  have hd := IsCovariantDerivativeOn.difference_apply
    covHat.isCovariantDerivativeOnUniv cov.isCovariantDerivativeOnUniv (hσ := hY)
  exact congrArg (fun A => A (X p)) hd

/-- The antisymmetric part of the connection difference is exactly the
difference of the torsions. The proof uses actual local extensions. -/
theorem connectionDifference_sub_flip
    (covHat cov : CovariantDerivative I E (fun p : M => TangentSpace I p))
    (p : M) (u v : TangentSpace I p) :
    connectionDifference covHat cov p u v - connectionDifference covHat cov p v u =
      covHat.torsion p u v - cov.torsion p u v := by
  have hu : MDiffAt (T% (extend E u)) p := mdifferentiableAt_extend ..
  have hv : MDiffAt (T% (extend E v)) p := mdifferentiableAt_extend ..
  have hDuv := connectionDifference_apply covHat cov (X := extend E u) hv
  have hDvu := connectionDifference_apply covHat cov (X := extend E v) hu
  simp only [extend_apply_self] at hDuv hDvu
  rw [hDuv, hDvu, covHat.torsion_apply_eq_extend, cov.torsion_apply_eq_extend]
  simp only [extend_apply_self]
  abel

theorem connectionDifference_symmetric
    (covHat cov : CovariantDerivative I E (fun p : M => TangentSpace I p))
    (hT : covHat.torsion = cov.torsion) (p : M) (u v : TangentSpace I p) :
    connectionDifference covHat cov p u v = connectionDifference covHat cov p v u := by
  apply sub_eq_zero.mp
  rw [connectionDifference_sub_flip, hT, sub_self]

/-- For two connections with equal torsion, diagonal collinearity implies
the unique pure trace expression on each actual tangent space. This result
does not assume a projective connection formula in its hypotheses. -/
theorem existsUnique_pureTrace_connectionDifference
    (covHat cov : CovariantDerivative I E (fun p : M => TangentSpace I p))
    (hT : covHat.torsion = cov.torsion) (p : M)
    (hdiag : ∀ v : TangentSpace I p,
      ∃ a : ℝ, connectionDifference covHat cov p v v = a • v) :
    ∃! ψ : TangentSpace I p →ₗ[ℝ] ℝ, ∀ u v,
      connectionDifference covHat cov p u v = ψ u • v + ψ v • u :=
  existsUnique_pureTrace _ (connectionDifference_symmetric covHat cov hT p) hdiag

/-- The canonical trace expression for the projective one-form. This is
defined without selecting pointwise witnesses. Smoothness is a separate
obligation, not part of the definition. -/
def projectiveOneForm
    (covHat cov : CovariantDerivative I E (fun p : M => TangentSpace I p)) (p : M) :
    TangentSpace I p →ₗ[ℝ] ℝ :=
  ((Module.finrank ℝ (TangentSpace I p) + 1 : ℝ)⁻¹) •
    (LinearMap.trace ℝ (TangentSpace I p)).comp (connectionDifference covHat cov p)

theorem projectiveOneForm_eq
    (covHat cov : CovariantDerivative I E (fun p : M => TangentSpace I p)) (p : M)
    (ψ : TangentSpace I p →ₗ[ℝ] ℝ)
    (hψ : ∀ u v, connectionDifference covHat cov p u v = ψ u • v + ψ v • u) :
    projectiveOneForm covHat cov p = ψ := by
  have hn : (Module.finrank ℝ (TangentSpace I p) + 1 : ℝ) ≠ 0 := by positivity
  ext u
  simp only [projectiveOneForm, LinearMap.smul_apply, LinearMap.comp_apply,
    smul_eq_mul, trace_recovery _ ψ hψ]
  exact inv_mul_cancel_left₀ hn (ψ u)

/-- The projective change formula for actual covariant derivatives, under
equal torsion and the still-explicit diagonal collinearity condition. -/
theorem covariantDerivative_eq_add_projectiveOneForm
    (covHat cov : CovariantDerivative I E (fun p : M => TangentSpace I p))
    (hT : covHat.torsion = cov.torsion) (p : M)
    (hdiag : ∀ v : TangentSpace I p,
      ∃ a : ℝ, connectionDifference covHat cov p v v = a • v)
    {Y : (p : M) → TangentSpace I p} (hY : MDiffAt (T% Y) p)
    (u : TangentSpace I p) :
    covHat Y p u = cov Y p u +
      projectiveOneForm covHat cov p u • Y p +
      projectiveOneForm covHat cov p (Y p) • u := by
  obtain ⟨ψ, hψ, _⟩ := existsUnique_pureTrace_connectionDifference covHat cov hT p hdiag
  rw [projectiveOneForm_eq covHat cov p ψ hψ]
  have hD := connectionDifference_apply covHat cov (X := fun _ => u) hY
  have hp := hψ u (Y p)
  rw [hD] at hp
  exact (sub_eq_iff_eq_add.mp hp).trans (by abel)

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.Projective
