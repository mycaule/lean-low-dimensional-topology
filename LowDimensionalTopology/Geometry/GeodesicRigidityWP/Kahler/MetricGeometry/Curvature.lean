module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.Tactic.Module

@[expose] public section
/-!
# Curvature acting on vector fields

The definitions here use mathlib's actual manifold tangent bundle, covariant
derivative and Lie bracket. They do not replace geometric hypotheses by an
abstract curvature family. Tensoriality, metric curvature symmetries and
pointwise packaging still have to be proved separately.
-/

noncomputable section

open Bundle
open scoped Manifold

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The actual covariant derivative `∇_X Y`, with the conventional field order. -/
def covariantAlong (cov : CovariantDerivative I E (fun p : M => TangentSpace I p))
    (X Y : (p : M) → TangentSpace I p) : (p : M) → TangentSpace I p :=
  fun p => cov Y p (X p)

/-- Curvature as the commutator of covariant derivatives, with the genuine
manifold Lie bracket correction and the convention used in the manuscript. -/
def curvatureOnFields (cov : CovariantDerivative I E (fun p : M => TangentSpace I p))
    (X Y Z : (p : M) → TangentSpace I p) : (p : M) → TangentSpace I p :=
  covariantAlong cov X (covariantAlong cov Y Z) -
    covariantAlong cov Y (covariantAlong cov X Z) -
    covariantAlong cov (VectorField.mlieBracket I X Y) Z

/-- A vector field is parallel when its covariant derivative vanishes at
every point. This uses the actual bundled connection, not an extra axiom. -/
def IsParallel (cov : CovariantDerivative I E (fun p : M => TangentSpace I p))
    (Z : (p : M) → TangentSpace I p) : Prop :=
  ∀ p, cov Z p = 0

@[simp]
theorem covariantAlong_zero_right
    (cov : CovariantDerivative I E (fun p : M => TangentSpace I p))
    (X : (p : M) → TangentSpace I p) : covariantAlong cov X 0 = 0 := by
  ext p
  simp [covariantAlong]

theorem covariantAlong_eq_zero_of_isParallel
    (cov : CovariantDerivative I E (fun p : M => TangentSpace I p))
    {Z : (p : M) → TangentSpace I p} (hZ : IsParallel cov Z)
    (X : (p : M) → TangentSpace I p) : covariantAlong cov X Z = 0 := by
  ext p
  simp [covariantAlong, hZ p]

/-- A parallel vector field is annihilated by curvature. No completeness,
curvature sign, or metric assumptions are needed for this geometric step. -/
theorem curvatureOnFields_eq_zero_of_isParallel
    (cov : CovariantDerivative I E (fun p : M => TangentSpace I p))
    {Z : (p : M) → TangentSpace I p} (hZ : IsParallel cov Z)
    (X Y : (p : M) → TangentSpace I p) :
    curvatureOnFields cov X Y Z = 0 := by
  simp [curvatureOnFields, covariantAlong_eq_zero_of_isParallel cov hZ]

/-- The constant-`μ` equation supplied by Mikeš's input implies that the
vector field lies in curvature nullity for a torsion-free connection.
This proves the differential step of the shorter argument on the actual
tangent bundle; it does not assume that the field is already parallel. -/
theorem curvatureOnFields_eq_zero_of_constant_covariantDerivative
    [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I 2 M]
    (cov : CovariantDerivative I E (fun p : M => TangentSpace I p))
    (htorsion : cov.torsion = 0) (μ : ℝ)
    (Λ : (p : M) → TangentSpace I p)
    (hΛ : ∀ p, cov Λ p = μ • ContinuousLinearMap.id ℝ (TangentSpace I p))
    (X Y : (p : M) → TangentSpace I p)
    (hX : ∀ p, MDiffAt (T% X) p) (hY : ∀ p, MDiffAt (T% Y) p) :
    curvatureOnFields cov X Y Λ = 0 := by
  have hAlong (W : (p : M) → TangentSpace I p) :
      covariantAlong cov W Λ = μ • W := by
    ext p
    simp [covariantAlong, hΛ p]
  simp only [curvatureOnFields, hAlong]
  ext p
  change cov (μ • Y) p (X p) - cov (μ • X) p (Y p) -
    μ • VectorField.mlieBracket I X Y p = 0
  rw [cov.isCovariantDerivativeOnUniv.smul_const μ (hY p),
    cov.isCovariantDerivativeOnUniv.smul_const μ (hX p)]
  simp only [smul_apply]
  have hT := cov.torsion_eq_zero_iff.mp htorsion (hX p) (hY p)
  calc
    μ • cov Y p (X p) - μ • cov X p (Y p) -
        μ • VectorField.mlieBracket I X Y p =
      μ • (cov Y p (X p) - cov X p (Y p) - VectorField.mlieBracket I X Y p) := by
        module
    _ = 0 := by rw [hT, sub_self, smul_zero]

/-- With a variable scalar in `∇Λ = μ Id`, the curvature is the wedge of
the actual manifold differential `dμ` with the identity. -/
theorem curvatureOnFields_of_scalar_covariantDerivative
    [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I 2 M]
    (cov : CovariantDerivative I E (fun p : M => TangentSpace I p))
    (htorsion : cov.torsion = 0) (μ : M → ℝ)
    (Λ : (p : M) → TangentSpace I p)
    (hΛ : ∀ p, cov Λ p = μ p • ContinuousLinearMap.id ℝ (TangentSpace I p))
    (X Y : (p : M) → TangentSpace I p) (p : M)
    (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p) (hμ : MDiffAt μ p) :
    curvatureOnFields cov X Y Λ p =
      mvfderiv I μ p (X p) • Y p - mvfderiv I μ p (Y p) • X p := by
  have hAlong (W : (p : M) → TangentSpace I p) :
      covariantAlong cov W Λ = μ • W := by
    ext q
    simp [covariantAlong, hΛ q]
  simp only [curvatureOnFields, hAlong, Pi.sub_apply]
  change cov (μ • Y) p (X p) - cov (μ • X) p (Y p) -
    μ p • VectorField.mlieBracket I X Y p = _
  rw [cov.isCovariantDerivativeOnUniv.leibniz hY hμ,
    cov.isCovariantDerivativeOnUniv.leibniz hX hμ]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply]
  have hT := cov.torsion_eq_zero_iff.mp htorsion hX hY
  rw [← hT]
  module

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry
