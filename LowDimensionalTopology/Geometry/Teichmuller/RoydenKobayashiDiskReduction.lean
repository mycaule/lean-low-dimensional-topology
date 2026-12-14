/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.RoydenKobayashiUpperBound
public import LowDimensionalTopology.Unproved.Teichmuller.RoydenKobayashiEquality

/-! The exact remaining disk Schwarz inequality implies the reverse
comparison through the literal positive finite disk chains. The original
Royden proposition then follows from the already proved sharp upper bound.
The disk Schwarz hypothesis is explicit and is not proved by local sections. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Metric Topology
open scoped Manifold ContDiff UpperHalfPlane Complex.UnitDisc ENNReal BigOperators

namespace LowDimensionalTopology.Geometry.Teichmuller.KobayashiCore
open Surfaces Hyperbolic

universe u
variable {M : Type u} [MetricSpace M] {d : ℕ} [ChartedSpace (Fin d → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]

/-- Every metric contracted by each actual holomorphic disk is bounded
above by the literal extended Kobayashi finite-chain infimum. -/
theorem edist_le_kobayashiEDist_of_diskSchwarz
    (hschwarz : ∀ f : extendedUnitDisc → M,
      (let := discRiemannSurface.toRiemannAtlas.toChartedSpace;
        ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) ω f) →
      ∀ u v, edist (f u) (f v) ≤ discPathEDist (discFiniteHomeomorph u) (discFiniteHomeomorph v))
    (p q : M) : edist p q ≤ kobayashiEDist (d := d) p q := by
  have hone (p q : M) : edist p q ≤ oneDiskEDist (d := d) p q := by
    let := discRiemannSurface.toRiemannAtlas.toChartedSpace
    unfold oneDiskEDist
    refine le_iInf fun f => ?_
    refine le_iInf fun hf => le_iInf fun u => le_iInf fun v =>
      le_iInf fun hu => le_iInf fun hv => ?_
    simpa only [hu, hv] using hschwarz f hf u v
  have hchain : ∀ (n : ℕ) (s : Fin (n + 2) → M),
      edist (s 0) (s (Fin.last (n + 1))) ≤
        ∑ j : Fin (n + 1), oneDiskEDist (d := d) (s j.castSucc) (s j.succ) := by
    intro n
    induction n with
    | zero =>
        intro s
        rw [Fin.sum_univ_one]
        exact hone _ _
    | succ n ih =>
        intro s
        let t : Fin (n + 2) → M := fun j => s j.castSucc
        rw [Fin.sum_univ_castSucc]
        change edist (t 0) (s (Fin.last (n + 2))) ≤
          (∑ j : Fin (n + 1), oneDiskEDist (d := d) (t j.castSucc) (t j.succ)) +
            oneDiskEDist (d := d) (t (Fin.last (n + 1))) (s (Fin.last (n + 2)))
        exact (edist_triangle _ (t (Fin.last (n + 1))) _).trans
          (add_le_add (ih t) (hone _ _))
  unfold kobayashiEDist
  refine le_iInf fun n => ?_
  unfold finiteChainEDist
  refine le_iInf fun s => le_iInf fun hp => le_iInf fun hq => ?_
  simpa only [hp, hq] using hchain n s

end LowDimensionalTopology.Geometry.Teichmuller.KobayashiCore

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces Hyperbolic KobayashiCore

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hΓ : LiZhongQC.IsFuchsian Γ) {p : ℍ → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)

local notation "hfree" => LiZhongQC.s27g_actsFreely hp
local notation "Z" => Fin (3 * g - 3) → ℂ

/-- The remaining analytic input, on each entire original holomorphic
disk, in the exact full-log normalization used by the book proposition. -/
def GammaHolomorphicDiskTeichSchwarz : Prop :=
  let := R.toRiemannAtlas.toChartedSpace
  let := gammaQCMetricSpace R hg hR hΓ hfree hp
  let := gammaBersChartedSpace R hg hR hΓ hfree hp
  let := gammaBers_isManifold R hg hR hΓ hfree hp
  let := discRiemannSurface.toRiemannAtlas.toChartedSpace
  ∀ f : extendedUnitDisc → LiZhongQC.TeichGamma Γ,
    ContMDiff 𝓘(ℂ) 𝓘(ℂ, Z) ω f → ∀ u v,
      ENNReal.ofReal (2 * LiZhongQC.teichDistanceGamma (f u) (f v)) ≤
        discPathEDist (discFiniteHomeomorph u) (discFiniteHomeomorph v)

/-- The one remaining Schwarz input gives the full original extended-value
Royden equality; the finite-chain and normalization steps are proved here. -/
theorem roydenKobayashiEquality_of_diskSchwarz
    (hschwarz : GammaHolomorphicDiskTeichSchwarz R hg hR hΓ hp) :
    Unproved.Teichmuller.RoydenKobayashiEquality R hg hR hΓ hp := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let := gammaQCMetricSpace R hg hR hΓ hfree hp
  let := gammaBersChartedSpace R hg hR hΓ hfree hp
  let := gammaBers_isManifold R hg hR hΓ hfree hp
  dsimp only [Unproved.Teichmuller.RoydenKobayashiEquality]
  intro a b
  apply le_antisymm (gamma_kobayashiEDist_le_teichDistance R hg hR hΓ hp a b)
  have hdisk : ∀ f : extendedUnitDisc → LiZhongQC.TeichGamma Γ,
      (let := discRiemannSurface.toRiemannAtlas.toChartedSpace;
        ContMDiff 𝓘(ℂ) 𝓘(ℂ, Z) ω f) → ∀ u v,
        edist (f u) (f v) ≤ discPathEDist (discFiniteHomeomorph u) (discFiniteHomeomorph v) := by
    intro f hf u v
    rw [edist_dist, gammaQCMetricSpace_dist R hg hR hΓ hfree hp]
    exact hschwarz f hf u v
  have h := edist_le_kobayashiEDist_of_diskSchwarz hdisk a b
  rwa [edist_dist, gammaQCMetricSpace_dist R hg hR hΓ hfree hp] at h

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
