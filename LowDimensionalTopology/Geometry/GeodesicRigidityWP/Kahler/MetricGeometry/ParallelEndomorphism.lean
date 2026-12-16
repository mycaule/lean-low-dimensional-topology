module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.Curvature
public import Mathlib.Geometry.Manifold.VectorBundle.Hom

@[expose] public section
/-!
# Parallel endomorphisms commute with curvature

These results concern mathlib's actual tangent bundle and covariant
derivative. Parallelness includes smoothness of the endomorphism field and
the equation `∇_X (B Z) = B (∇_X Z)` on smooth vector fields.
Commutation with the curvature expression is proved
from that equation, rather than included as a hypothesis.

The connection's smoothness is an explicit hypothesis. No assertion is made
here that mathlib's constructed Levi-Civita connection has that smoothness.
-/

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth connection sends smooth vector fields to a smooth covariant
derivative along a smooth vector field. -/
theorem contMDiff_covariantAlong
    (cov : CovariantDerivative I E (fun p : M => TangentSpace I p))
    [hcov : cov.ContMDiffCovariantDerivative ∞]
    {X Z : (p : M) → TangentSpace I p}
    (hX : CMDiff ∞ (T% X)) (hZ : CMDiff ∞ (T% Z)) :
    CMDiff ∞ (T% (covariantAlong cov X Z)) := by
  have hZ' : CMDiff[Set.univ] (∞ + 1) (T% Z) := by
    simpa using hZ.contMDiffOn
  have hcovZ := hcov.contMDiff.contMDiff hZ'
  have hcovZ' : CMDiff ∞
      (fun p => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun p : M => TangentSpace I p →L[ℝ] TangentSpace I p) p (cov Z p)) := by
    simpa only [contMDiffOn_univ] using hcovZ
  simpa only [covariantAlong] using hcovZ'.clm_bundle_apply hX

/-- A smooth endomorphism field satisfying `∇B = 0`, stated as compatibility
with covariant differentiation on smooth vector fields. No curvature
identity is included in this definition. -/
structure IsParallelEndomorphism
    (cov : CovariantDerivative I E (fun p : M => TangentSpace I p))
    (B : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p) : Prop where
  /-- The endomorphism field is a smooth section of the hom bundle. -/
  contMDiff : CMDiff ∞
    (fun p => TotalSpace.mk' (E →L[ℝ] E)
      (E := fun p : M => TangentSpace I p →L[ℝ] TangentSpace I p) p (B p))
  /-- The covariant derivative of the endomorphism field vanishes. -/
  covariantAlong_eq : ∀ (X Z : (p : M) → TangentSpace I p),
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Z) →
      covariantAlong cov X (fun p => B p (Z p)) =
        fun p => B p (covariantAlong cov X Z p)

/-- A parallel endomorphism field maps smooth vector fields to smooth
vector fields, by smoothness of its section of the hom bundle. -/
theorem IsParallelEndomorphism.contMDiff_apply
    {cov : CovariantDerivative I E (fun p : M => TangentSpace I p)}
    {B : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p}
    (hB : IsParallelEndomorphism cov B)
    {Z : (p : M) → TangentSpace I p} (hZ : CMDiff ∞ (T% Z)) :
    CMDiff ∞ (T% (fun p => B p (Z p))) :=
  hB.contMDiff.clm_bundle_apply hZ

/-- A parallel tangent-bundle endomorphism commutes with curvature acting
on smooth vector fields. The proof expands the actual commutator of
covariant derivatives and uses smoothness for its intermediate fields. -/
theorem curvatureOnFields_parallelEndomorphism
    [CompleteSpace E]
    (cov : CovariantDerivative I E (fun p : M => TangentSpace I p))
    [cov.ContMDiffCovariantDerivative ∞]
    (B : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p)
    (hB : IsParallelEndomorphism cov B)
    {X Y Z : (p : M) → TangentSpace I p}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) :
    curvatureOnFields cov X Y (fun p => B p (Z p)) =
      fun p => B p (curvatureOnFields cov X Y Z p) := by
  have hYZ := contMDiff_covariantAlong cov hY hZ
  have hXZ := contMDiff_covariantAlong cov hX hZ
  let : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by simp)
  let : IsManifold I (∞ + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  have hXY : CMDiff ∞ (T% (VectorField.mlieBracket I X Y)) :=
    ContDiff.mlieBracket_vectorField (m := (⊤ : ℕ∞)) (n := (⊤ : ℕ∞))
      hX hY (by simp)
  unfold curvatureOnFields
  rw [hB.covariantAlong_eq Y Z hY hZ, hB.covariantAlong_eq X Z hX hZ,
    hB.covariantAlong_eq X (covariantAlong cov Y Z) hX hYZ,
    hB.covariantAlong_eq Y (covariantAlong cov X Z) hY hXZ,
    hB.covariantAlong_eq (VectorField.mlieBracket I X Y) Z hXY hZ]
  ext p
  simp only [Pi.sub_apply, map_sub]

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry
