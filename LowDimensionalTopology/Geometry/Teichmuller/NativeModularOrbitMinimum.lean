module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeModularProperAction
public import LowDimensionalTopology.Geometry.Teichmuller.NativeQCModularComparison
public import LowDimensionalTopology.Geometry.Teichmuller.NativeBoundedModularSubsequence
public import Mathlib.Data.Set.Finite.Lemmas

/-!
# Closest representatives in an actual native modular orbit

For two fixed native marked points, the infimum of their full-log QC
distances after actual mapping classes is attained. The original finite-ball
transporter theorem makes the classes which improve the identity class a
finite nonempty set. Its half-log convention is converted explicitly.

Uniform bounds on these actual orbit infima therefore supply bounded
representatives of the same sequence and a convergent adjusted subsequence.
No thickness-to-boundedness statement or fixed-element displacement minimum
is used here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter
open scoped Topology Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)

/-- A closest point of the actual mapping class orbit of `b` to `a` exists,
with distance exactly the original full-log infimum over those classes. -/
theorem exists_minimizing_mappingClass
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (a b : TeichmullerSpace.{0, 0} R) :
    ∃ χ : MappingClassGroup R,
      fromQCDistance R a (χ • b) =
        sInf (range (fun η : MappingClassGroup R => fromQCDistance R a (η • b))) := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let : MetricSpace (TeichmullerSpace.{0, 0} R) := qcMetricSpace R hg hgenus
  let hR := R.hasSourceGenus hgenus
  obtain ⟨Γ, p, _hΓ, _hfree, hp⟩ :=
    LiZhongQC.s22hg_exists_fuchsian_uniformization hg hR
  let D := fromQCDistance R a b
  have hD : 0 ≤ D := (dist_nonneg : 0 ≤ dist a b)
  let S : Set (MappingClassGroup R) :=
    {χ | fromQCDistance R a (χ • b) ≤ D}
  have hS : S.Finite := by
    have hF := SourceQCModular.finite_ball_transporter hg hR hp (toSource R a) (D + 1)
    apply (hF.preimage (MappingClassGroup.toQCModular_injective R).injOn).subset
    intro χ hχ
    change fromQCDistance R a (χ • b) ≤ D at hχ
    have hfirst : D =
        2 * LiZhongQC.teichDistance (toSource R a) (toSource R b) :=
      QCBookMetric.bookDistance_eq_two_mul _ _
    have hsecond : fromQCDistance R a (χ • b) =
        2 * LiZhongQC.teichDistance (toSource R a)
          (MappingClassGroup.toQCModular R χ • toSource R b) := by
      rw [← toSource_smul R χ b]
      exact QCBookMetric.bookDistance_eq_two_mul _ _
    exact ⟨toSource R b, by linarith, by linarith⟩
  have hone : (1 : MappingClassGroup R) ∈ S := by
    change fromQCDistance R a (1 • b) ≤ fromQCDistance R a b
    simp only [one_smul, le_refl]
  obtain ⟨χ, hχ, hminS⟩ :=
    Set.exists_min_image S (fun η => fromQCDistance R a (η • b)) hS ⟨1, hone⟩
  have hmin (η : MappingClassGroup R) :
      fromQCDistance R a (χ • b) ≤ fromQCDistance R a (η • b) := by
    by_cases hη : η ∈ S
    · exact hminS η hη
    · exact le_trans hχ (le_of_lt (lt_of_not_ge hη))
  have hleast : IsLeast
      (range (fun η : MappingClassGroup R => fromQCDistance R a (η • b)))
      (fromQCDistance R a (χ • b)) := by
    refine ⟨⟨χ, rfl⟩, ?_⟩
    rintro _ ⟨η, rfl⟩
    exact hmin η
  exact ⟨χ, hleast.csInf_eq.symm⟩

/-- A uniform bound for the actual orbit infima supplies actual mapping
classes and the original strict convergent-subsequence conclusion. -/
theorem exists_tendsto_subseq_of_bounded_modular_orbit_distance
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (points : ℕ → TeichmullerSpace.{0, 0} R)
    (a : TeichmullerSpace.{0, 0} R) (r : ℝ)
    (hbound : ∀ n,
      sInf (range (fun χ : MappingClassGroup R =>
        fromQCDistance R a (χ • points n))) ≤ r) :
    let mT := fromQCMetricSpace R hg hgenus (canonicalHandleGroupPresentation g)
    letI : MetricSpace (TeichmullerSpace.{0, 0} R) := mT
    letI : TopologicalSpace (TeichmullerSpace.{0, 0} R) :=
      mT.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ (χ : ℕ → MappingClassGroup R) (q : TeichmullerSpace.{0, 0} R),
        Tendsto (fun n => χ n • points (σ n)) atTop (𝓝 q) := by
  classical
  let mT := fromQCMetricSpace R hg hgenus (canonicalHandleGroupPresentation g)
  let : MetricSpace (TeichmullerSpace.{0, 0} R) := mT
  let : TopologicalSpace (TeichmullerSpace.{0, 0} R) :=
    mT.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  choose χ hχ using fun n => exists_minimizing_mappingClass R hg hgenus a (points n)
  have hbound' (n : ℕ) : fromQCDistance R a (χ n • points n) ≤ r :=
    (hχ n).trans_le (hbound n)
  obtain ⟨σ, hσ, q, hq⟩ := exists_tendsto_subseq_of_bounded_modular_adjustments
    R hg hgenus points χ a r hbound'
  exact ⟨σ, hσ, (fun n => χ (σ n)), q, hq⟩

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
