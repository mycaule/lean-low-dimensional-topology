module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry.Curvature
public import LowDimensionalTopology.External.DifferentialGeometry.Geometry.Connection.MetricCompatibility.Defs
public import Mathlib.Geometry.Manifold.VectorBundle.Hom

@[expose] public section

/-!
# The Sinyukov integrability equation on the actual tangent bundle

We express the covariant derivative of an endomorphism field by its action
on sections: `(∇_v L) Z = ∇_v (L Z) - L (∇_v Z)`. The Sinyukov equation
below is this first-order differential equation for the actual connection.
It is not a replacement hypothesis for the second-order integrability
equation proved here.
-/

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry

open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Apply a genuine tangent-bundle endomorphism field to a vector field. -/
def endomorphismApply
    (L : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p)
    (Z : (p : M) → TangentSpace I p) : (p : M) → TangentSpace I p :=
  fun p => L p (Z p)

/-- Sinyukov's first-order PDE, using the actual connection and smooth
test sections. The argument `v` is an arbitrary tangent vector at `p`. -/
def SatisfiesSinyukovEquation
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M)
    (L : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p)
    (Λ : (p : M) → TangentSpace I p) : Prop :=
  ∀ (Z : (p : M) → TangentSpace I p),
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Z) →
    ∀ (p : M) (v : TangentSpace I p),
      cov (endomorphismApply L Z) p v = L p (cov Z p v) +
        g.inner p v (Z p) • Λ p + g.inner p (Λ p) (Z p) • v

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem metric_inner_mdifferentiableAt
    (g : SmoothRiemannianMetric I M)
    {X Y : (p : M) → TangentSpace I p} {p : M}
    (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p) :
    MDiffAt (fun q : M => g.inner q (X q) (Y q)) p := by
  have hg := g.contMDiff.mdifferentiableAt (x := p) (by simp)
  have htotal : MDifferentiableAt I (I.prod 𝓘(ℝ, ℝ))
      (fun q : M => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q
        (g.inner q (X q) (Y q))) p :=
    MDifferentiableAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E) hg hX hY
  rw [mdifferentiableAt_totalSpace] at htotal
  exact htotal.2

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- Smooth connections take covariant derivatives of smooth fields to
smooth fields. This is obtained from the actual upstream connection API. -/
theorem covariantAlong_contMDiff
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {X Z : (p : M) → TangentSpace I p}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Z)) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (covariantAlong cov X Z)) := by
  have hop : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : M => (⟨p, cov Z p⟩ : TotalSpace (E →L[ℝ] E)
        (fun p : M => TangentSpace I p →L[ℝ] TangentSpace I p))) Set.univ :=
    hcov.contMDiff.contMDiff (σ := Z) (by simpa using hZ.contMDiffOn)
  intro p
  exact (hop.contMDiffAt Filter.univ_mem).clm_bundle_apply (hX p)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- Differentiate the first-order Sinyukov equation once. This expansion
uses the actual covariant Leibniz rule and metric compatibility. -/
theorem sinyukov_second_derivative
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (g : SmoothRiemannianMetric I M) (hmetric : IsMetricCompatible cov g)
    (L : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p)
    (hL : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun p : M => TangentSpace I p →L[ℝ] TangentSpace I p) p (L p)))
    (Λ X Y Z : (p : M) → TangentSpace I p)
    (hΛ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Λ))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Z))
    (hSin : SatisfiesSinyukovEquation cov g L Λ) (p : M) :
    covariantAlong cov X (covariantAlong cov Y (endomorphismApply L Z)) p =
      L p (covariantAlong cov X (covariantAlong cov Y Z) p) +
      g.inner p (X p) (covariantAlong cov Y Z p) • Λ p +
      g.inner p (Λ p) (covariantAlong cov Y Z p) • X p +
      (g.inner p (covariantAlong cov X Y p) (Z p) +
        g.inner p (Y p) (covariantAlong cov X Z p)) • Λ p +
      g.inner p (Y p) (Z p) • covariantAlong cov X Λ p +
      (g.inner p (covariantAlong cov X Λ p) (Z p) +
        g.inner p (Λ p) (covariantAlong cov X Z p)) • Y p +
      g.inner p (Λ p) (Z p) • covariantAlong cov X Y p := by
  have hYZ := covariantAlong_contMDiff cov hY hZ
  have hA : MDiffAt (T% (endomorphismApply L (covariantAlong cov Y Z))) p :=
    ((hL p).clm_bundle_apply (F₁ := E) (F₂ := E) (hYZ p)).mdifferentiableAt (by simp)
  have hΛp := hΛ.mdifferentiableAt (x := p) (by simp)
  have hYp := hY.mdifferentiableAt (x := p) (by simp)
  have hZp := hZ.mdifferentiableAt (x := p) (by simp)
  have hf := metric_inner_mdifferentiableAt g hYp hZp
  have hk := metric_inner_mdifferentiableAt g hΛp hZp
  have hB := hf.smul_section hΛp
  have hC := hk.smul_section hYp
  have hfield : covariantAlong cov Y (endomorphismApply L Z) =
      endomorphismApply L (covariantAlong cov Y Z) +
        (fun q => g.inner q (Y q) (Z q)) • Λ +
        (fun q => g.inner q (Λ q) (Z q)) • Y := by
    funext q
    exact hSin Z hZ q (Y q)
  change cov (covariantAlong cov Y (endomorphismApply L Z)) p (X p) = _
  rw [hfield, cov.isCovariantDerivativeOnUniv.add (mdifferentiableAt_add_section hA hB) hC,
    cov.isCovariantDerivativeOnUniv.add hA hB,
    cov.isCovariantDerivativeOnUniv.leibniz hΛp hf,
    cov.isCovariantDerivativeOnUniv.leibniz hYp hk]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply]
  rw [hSin (covariantAlong cov Y Z) hYZ p (X p),
    hmetric.mvfderiv_inner (X p) hYp hZp,
    hmetric.mvfderiv_inner (X p) hΛp hZp]
  simp only [covariantAlong]
  module

/-- The full commutator integrability equation, obtained by differentiating
the first-order Sinyukov equation and cancelling the actual torsion.

The left side is `[R(X,Y),L] Z`, with curvature defined by covariant
derivatives and the genuine manifold Lie bracket. The right side is the
four-term integrability tensor with `H v = ∇_v Λ`.
-/
theorem sinyukov_integrability
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (htorsion : cov.torsion = 0)
    (g : SmoothRiemannianMetric I M) (hmetric : IsMetricCompatible cov g)
    (L : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p)
    (hL : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun p : M => TangentSpace I p →L[ℝ] TangentSpace I p) p (L p)))
    (Λ X Y Z : (p : M) → TangentSpace I p)
    (hΛ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Λ))
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Z))
    (hSin : SatisfiesSinyukovEquation cov g L Λ) (p : M) :
    curvatureOnFields cov X Y (endomorphismApply L Z) p -
        L p (curvatureOnFields cov X Y Z p) =
      g.inner p (Y p) (Z p) • cov Λ p (X p) +
        g.inner p (cov Λ p (X p)) (Z p) • Y p -
        g.inner p (X p) (Z p) • cov Λ p (Y p) -
        g.inner p (cov Λ p (Y p)) (Z p) • X p := by
  have hXY := sinyukov_second_derivative cov g hmetric L hL Λ X Y Z
    hΛ hY hZ hSin p
  have hYX := sinyukov_second_derivative cov g hmetric L hL Λ Y X Z
    hΛ hX hZ hSin p
  have hbr := hSin Z hZ p (VectorField.mlieBracket I X Y p)
  have htor := cov.torsion_eq_zero_iff.mp htorsion
    (hX.mdifferentiableAt (x := p) (by simp))
    (hY.mdifferentiableAt (x := p) (by simp))
  change covariantAlong cov X Y p - covariantAlong cov Y X p =
    VectorField.mlieBracket I X Y p at htor
  change (covariantAlong cov X (covariantAlong cov Y (endomorphismApply L Z)) p -
      covariantAlong cov Y (covariantAlong cov X (endomorphismApply L Z)) p -
      cov (endomorphismApply L Z) p (VectorField.mlieBracket I X Y p)) -
    L p (covariantAlong cov X (covariantAlong cov Y Z) p -
      covariantAlong cov Y (covariantAlong cov X Z) p -
      cov Z p (VectorField.mlieBracket I X Y p)) = _
  rw [hXY, hYX, hbr]
  simp only [map_sub]
  rw [← htor]
  simp only [map_sub, sub_apply]
  change _ =
    g.inner p (Y p) (Z p) • covariantAlong cov X Λ p +
      g.inner p (covariantAlong cov X Λ p) (Z p) • Y p -
      g.inner p (X p) (Z p) • covariantAlong cov Y Λ p -
      g.inner p (covariantAlong cov Y Λ p) (Z p) • X p
  module

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Kahler.MetricGeometry
