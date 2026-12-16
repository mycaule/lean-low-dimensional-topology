module

public import LowDimensionalTopology.Geometry.Teichmuller.Space
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.Closed
public import LowDimensionalTopology.Geometry.Teichmuller.WeilPeterssonIntegral
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Length
public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Orbifold.BeltramiPresentation

/-!
# Marked finite-type surfaces and the unnormalised Weil–Petersson tensor

Start with the closed surfaces and smooth markings of the Teichmüller library.
Punctures are individually labelled. The homotopy on the compactification
fixes them and does not let an interior point cross a puncture. For no
punctures this recovers the original marked-surface quotient.

The tangent coordinates below use Beltrami deformation, so one cannot freely
rescale the harmonic representatives of tangent vectors. We use the library's
hyperbolic integral with curvature -1 and no division by total area.
-/

@[expose] public section

noncomputable section

open MeasureTheory DifferentialGeometry Filter
open scoped UpperHalfPlane Manifold ContDiff Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP

open Surfaces Teichmuller

/-- A compact oriented reference surface and an ordered list of distinct punctures. -/
structure Surface (g n : ℕ) where
  X : Type
  topology : TopologicalSpace X
  closed : @ClosedRiemannSurface X topology
  genus : letI := topology; closed.HasGenus g
  labels : Fin n ↪ X

attribute [instance] Surface.topology

variable {g n : ℕ}

namespace Surface

variable (S : Surface g n)

/-- A marking of the compactification. The images of the labels are the punctures. -/
abbrev Marking := MarkedRiemannSurface.{0,0} S.closed

/-- The punctured target of a marking. -/
def interior (A : S.Marking) : Set A.carrier :=
  (Set.range (fun i => A.markingMap (S.labels i)))ᶜ

/-- Compatibility of a change of target with the labelled marking. -/
def Compatible (A B : S.Marking) (h : A.carrier ≃ₜ B.carrier) : Prop :=
  ∃ H : ContinuousMap.Homotopy ((ContinuousMap.ofClass h).comp A.markingMap) B.markingMap,
    (∀ t i, H (t, S.labels i) = B.markingMap (S.labels i)) ∧
      ∀ t x, x ∉ Set.range S.labels → H (t, x) ∈ S.interior B

/-- Marked conformal equivalence, including each labelled puncture. -/
def Equivalent (A B : S.Marking) : Prop :=
  ∃ h : A.carrier ≃ₜ B.carrier,
    RiemannAnalyticMap A.surface.toRiemannAtlas B.surface.toRiemannAtlas h ∧ S.Compatible A B h

/-- A presentation of the quotient, allowing a different type for its WP metric. -/
structure Points (T : Type*) where
  project : S.Marking → T
  onto : Function.Surjective project
  eq_iff : ∀ A B, project A = project B ↔ S.Equivalent A B

/-- With no punctures the homotopy condition reduces to free homotopy. -/
theorem equivalent_closed (R : Surface g 0) (A B : R.Marking) :
    R.Equivalent A B ↔ A.Equivalent B := by
  constructor
  · rintro ⟨h, hh, H, _, _⟩
    exact ⟨h, hh, ⟨H⟩⟩
  · rintro ⟨h, hh, ⟨H⟩⟩
    refine ⟨h, hh, H, fun _ i => Fin.elim0 i, ?_⟩
    rintro t x _ ⟨i, _⟩
    exact Fin.elim0 i

/-- The actual quotient used in the book supplies the closed presentation. -/
def closedPoints (R : Surface g 0) : R.Points (TeichmullerSpace.{0,0} R.closed) where
  project := TeichmullerSpace.mk
  onto := Quotient.mk_surjective
  eq_iff A B := (TeichmullerSpace.mk_eq_mk_iff A B).trans (R.equivalent_closed A B).symm

/-- Any such closed presentation is equivalent to the original quotient. -/
def Points.closedEquiv {R : Surface g 0} {T : Type*} (P : R.Points T) :
    TeichmullerSpace.{0,0} R.closed ≃ T := by
  let f : TeichmullerSpace.{0,0} R.closed → T :=
    Quotient.lift P.project fun A B h => (P.eq_iff A B).mpr ((R.equivalent_closed A B).mpr h)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b
    obtain ⟨A, rfl⟩ := R.closedPoints.onto a
    obtain ⟨B, rfl⟩ := R.closedPoints.onto b
    exact fun h => (R.closedPoints.eq_iff A B).mpr ((P.eq_iff A B).mp h)
  · intro t
    obtain ⟨A, rfl⟩ := P.onto t
    exact ⟨R.closedPoints.project A, rfl⟩

/-- A holomorphic universal covering onto the punctured target. -/
structure Cover (A : S.Marking) where
  proj : ℍ → A.carrier
  range : Set.range proj = S.interior A
  covers : IsCoveringMapOn proj (S.interior A)
  holomorphic :
    letI := A.surface.toRiemannAtlas.toChartedSpace
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) proj

/-- The point obtained by deforming a marking with coefficient μ. The change
of marking lifts to a solution of the Beltrami equation on the upper half-plane. -/
def Deforms {T : Type*} (P : S.Points T) {A : S.Marking} (a : S.Cover A)
    (μ : ℍ → ℂ) (q : T) : Prop :=
  ∃ (B : S.Marking) (b : S.Cover B) (h : A.carrier ≃ₜ B.carrier) (w : ℍ ≃ₜ ℍ),
    P.project B = q ∧ S.Compatible A B h ∧ (∀ z, b.proj (w z) = h (a.proj z)) ∧
    LiZhongQC.IsGenHomeoSolution (fun z => ↑(w (UpperHalfPlane.ofComplex z)))
      (μ ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} 2

end Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : Type*} [MetricSpace T] [ChartedSpace E T] [IsManifold 𝓘(ℝ, E) ∞ T]

/-- A pointwise upper-half-plane realisation of the harmonic Beltrami chart.
The coordinate derivative at the centre identifies the coefficient with
the specified tangent vector. -/
structure HarmonicChart {S : Surface g n} (P : S.Points T)
    (B : Orbifold.BeltramiPresentation 𝓘(ℝ, E) T ℍ) (p : T) where
  marking : S.Marking
  represents : P.project marking = p
  cover : S.Cover marking
  region : Set ℍ
  measurable : MeasurableSet region
  fundamental : ∀ᵐ z ∂(volume : Measure ℍ), ∃! w, w ∈ region ∧ cover.proj w = cover.proj z
  area : B.area p = (volume : Measure ℍ).restrict region
  harmonic : ∀ v, ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ {z | 0 < z.im} ∧
    B.coefficient p v = WeilPetersson.harmonicBeltrami (fun z => φ z)
  chart : OpenPartialHomeomorph E T
  zero : 0 ∈ chart.source
  centre : chart 0 = p
  smooth : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ chart 0
  derivative : ∀ v : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) chart 0 v = v
  deforms : ∀ᶠ v : E in 𝓝 0, S.Deforms P cover (B.coefficient p v) (chart v)

/-- A smooth Riemannian presentation of the labelled WP space. No curvature,
dimension, connectedness or boundary theorem is included in these data. -/
structure WP (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Type*) [MetricSpace T] [ChartedSpace E T] [IsManifold 𝓘(ℝ, E) ∞ T] (g n : ℕ) where
  surface : Surface g n
  points : surface.Points T
  beltrami : Orbifold.BeltramiPresentation 𝓘(ℝ, E) T ℍ
  charts : ∀ p, HarmonicChart points beltrami p
  metric : SmoothRiemannianMetric 𝓘(ℝ, E) T
  inner : ∀ p v w, metric.inner p v w =
    (WeilPetersson.beltramiPairing (charts p).region (beltrami.coefficient p v) (beltrami.coefficient p w)).re
  length : LengthMetric metric

/-- Reconcile the weighted flat integral in the library with the hyperbolic
area integral used for the two orbifold covers. -/
theorem WP.tensor_eq (W : WP E T g n) (p : T) (v w : TangentSpace 𝓘(ℝ, E) p) :
    W.metric.inner p v w = W.beltrami.realTensor p v w := by
  rw [W.inner, WeilPetersson.beltramiPairing_eq_hyperbolicIntegral _ (W.charts p).measurable]
  unfold Orbifold.BeltramiPresentation.realTensor Orbifold.BeltramiPresentation.pairing
  rw [(W.charts p).area]

end LowDimensionalTopology.Geometry.GeodesicRigidityWP
