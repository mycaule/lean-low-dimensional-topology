module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeAhlforsWeillNeighborhood
public import Mathlib.Topology.Compactness.SigmaCompact

/-!
# The countable compact covering in the original Gamma Stein statement

For the given closed reference surface and its actual uniformization, the
existing original Gamma Bers coordinates are an open embedding into the
finite-dimensional complex coordinate space. Their original QC topology
is therefore locally compact and second countable, hence sigma compact.
This supplies the countable compact covering clause of the existing Stein
statement, without proving any of its three Cartan conditions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace

open Surfaces

/-- The exact original group Teichmuller space of the given closed reference
has a countable compact covering for its actual full-log QC topology. -/
theorem gammaQC_sigmaCompact
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hΓ : LiZhongQC.IsFuchsian Γ) {p : ℍ → X}
    (hp : letI := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p) :
    letI := R.toRiemannAtlas.toChartedSpace
    let mΓ := gammaQCMetricSpace R hg hgenus hΓ (LiZhongQC.s27g_actsFreely hp) hp
    letI : MetricSpace (LiZhongQC.TeichGamma Γ) := mΓ
    letI : TopologicalSpace (LiZhongQC.TeichGamma Γ) :=
      mΓ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    SigmaCompactSpace (LiZhongQC.TeichGamma Γ) := by
  let := R.toRiemannAtlas.toChartedSpace
  let mΓ := gammaQCMetricSpace R hg hgenus hΓ (LiZhongQC.s27g_actsFreely hp) hp
  let : MetricSpace (LiZhongQC.TeichGamma Γ) := mΓ
  let : TopologicalSpace (LiZhongQC.TeichGamma Γ) :=
    mΓ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have hG := gammaBersCoordinates_isOpenEmbedding R hg hgenus hΓ
    (LiZhongQC.s27g_actsFreely hp) hp
  let : LocallyCompactSpace (LiZhongQC.TeichGamma Γ) := hG.locallyCompactSpace
  let : SecondCountableTopology (LiZhongQC.TeichGamma Γ) :=
    hG.isEmbedding.secondCountableTopology
  infer_instance

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
