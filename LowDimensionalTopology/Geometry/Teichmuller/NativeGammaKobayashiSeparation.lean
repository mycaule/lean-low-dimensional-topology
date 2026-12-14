module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeGammaHolomorphicSeparation
public import LowDimensionalTopology.Geometry.Teichmuller.LiteralKobayashiAxioms
public import LowDimensionalTopology.Geometry.Teichmuller.LiteralKobayashiFiniteness
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.Disk.SchwarzPickDistance
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Separation by the original Gamma Kobayashi chain distance

The same global Bers embedding has bounded image and separates points.
Normalize one of its scalar coordinates into the disk. The existing
distance-level Schwarz--Pick theorem bounds its actual Poincare distance
by every original disk cost and every original finite-chain cost. Thus zero
chain distance contradicts a separating coordinate. Connectedness of
the same Bers image supplies finiteness and the real-valued conclusion.

This concerns the original Gamma quotient, QC topology, and Bers atlas.
It neither identifies the distance with the Teichmuller distance nor
constructs a general bounded-domain or Caratheodory framework.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Metric Topology
open scoped Manifold ContDiff Complex.UnitDisc UpperHalfPlane ENNReal BigOperators

namespace LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
open Surfaces Hyperbolic KobayashiCore

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    (hΓ : LiZhongQC.IsFuchsian Γ) {p : UpperHalfPlane → X}
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ p)

local notation "hfree" => LiZhongQC.s27g_actsFreely hp
local notation "hP" => canonicalHandleGroupPresentation g
local notation "Z" => Fin (3 * g - 3) → ℂ
local notation "BC" => bersCoordinates R hg hgenus hP hΓ hfree hp
local notation "Δ" => extendedUnitDisc

/-- The literal extended Kobayashi distance on the original Gamma Bers
manifold separates points. Its global bound is the outer bound on the
entire same Bers image, not the Ahlfors--Weill inner neighborhood. -/
theorem gamma_kobayashiEDist_eq_zero_iff :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    letI := R.t2Space
    letI := R.connectedSpace
    letI := R.compactSpace
    letI := gammaQCMetricSpace R hg hgenus hΓ hfree hp
    letI := gammaBersChartedSpace R hg hgenus hΓ hfree hp
    letI := gammaBers_isManifold R hg hgenus hΓ hfree hp
    ∀ a b : LiZhongQC.TeichGamma Γ,
      kobayashiEDist (d := 3 * g - 3) a b = 0 ↔ a = b := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let := gammaQCMetricSpace R hg hgenus hΓ hfree hp
  let := gammaBersChartedSpace R hg hgenus hΓ hfree hp
  let := gammaBers_isManifold R hg hgenus hΓ hfree hp
  let : Nonempty (LiZhongQC.TeichGamma Γ) := ⟨LiZhongQC.TeichGamma.origin Γ⟩
  intro a b
  constructor
  · intro hab
    by_contra hne
    obtain ⟨χ, hχhol, hχnorm, hχsep⟩ :=
      gamma_exists_bounded_holomorphic_separator R hg hgenus hΓ hp a b hne
    let F : LiZhongQC.TeichGamma Γ → 𝔻 := fun z => ⟨χ z, by
      simpa only [Subsemigroup.mem_unitBall] using! hχnorm z⟩
    let T : LiZhongQC.TeichGamma Γ → UpperHalfPlane := fun z => discToHalfPlane (F z)
    have hone (x y : LiZhongQC.TeichGamma Γ) :
        edist (T x) (T y) ≤ oneDiskEDist (d := 3 * g - 3) x y := by
      let := discRiemannSurface.toRiemannAtlas.toChartedSpace
      let : IsManifold 𝓘(ℂ) ω Δ := discRiemannSurface.toRiemannAtlas.isManifold
      let D : Δ → 𝔻 := discFiniteHomeomorph
      unfold oneDiskEDist
      refine le_iInf fun f => le_iInf fun hf => le_iInf fun u =>
        le_iInf fun v => le_iInf fun hu => le_iInf fun hv => ?_
      change edist (T x) (T y) ≤ discPathEDist (D u) (D v)
      let Ψ : ℂ → ℂ := χ ∘ f ∘ discFiniteChart.symm
      have hdisc : discFiniteChart ∈ atlas ℂ Δ := by
        change discFiniteChart ∈ discRiemannSurface.charts
        exact discFiniteChart_mem
      have hinv : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω discFiniteChart.symm LiZhongQC.unitDisc := by
        simpa only [discFiniteChart_target, LiZhongQC.unitDisc] using
          contMDiffOn_symm_of_mem_maximalAtlas
            (I := 𝓘(ℂ)) (n := ω) (IsManifold.subset_maximalAtlas hdisc)
      have hΨ : DifferentiableOn ℂ Ψ LiZhongQC.unitDisc :=
        ((hχhol.comp hf).comp_contMDiffOn hinv).contDiffOn.differentiableOn (by simp)
      have hΨmaps : MapsTo Ψ LiZhongQC.unitDisc LiZhongQC.unitDisc := by
        intro z _hz
        exact mem_ball_zero_iff.mpr (hχnorm (f (discFiniteChart.symm z)))
      have hval (z : Δ) :
          discSelfMap Ψ hΨmaps (D z) = F (f z) := by
        apply Subtype.ext
        change χ (f (discFiniteChart.symm (discFiniteChart z))) = χ (f z)
        rw [discFiniteChart.left_inv (discFiniteChart_source.symm ▸ Set.mem_univ z)]
      have hsp := disc_schwarz_pick_distance hΨ hΨmaps
        (D u) (D v)
      simp only [hval, discPathDist_eq_halfPlane] at hsp
      rw [← hu, ← hv, edist_dist, discPathEDist_eq_halfPlane, piecewisePathEDist_eq_metric]
      exact ENNReal.ofReal_le_ofReal hsp
    have hchain : ∀ (n : ℕ) (s : Fin (n + 2) → LiZhongQC.TeichGamma Γ),
        edist (T (s 0)) (T (s (Fin.last (n + 1)))) ≤
          ∑ j : Fin (n + 1), oneDiskEDist (d := 3 * g - 3) (s j.castSucc) (s j.succ) := by
      intro n
      induction n with
      | zero =>
          intro s
          rw [Fin.sum_univ_one]
          exact hone (s 0) (s 1)
      | succ n ih =>
          intro s
          let t : Fin (n + 2) → LiZhongQC.TeichGamma Γ := fun j => s j.castSucc
          rw [Fin.sum_univ_castSucc]
          change edist (T (t 0)) (T (s (Fin.last (n + 2)))) ≤
            (∑ j : Fin (n + 1), oneDiskEDist (d := 3 * g - 3) (t j.castSucc) (t j.succ)) +
              oneDiskEDist (d := 3 * g - 3) (t (Fin.last (n + 1))) (s (Fin.last (n + 2)))
          exact (edist_triangle _ (T (t (Fin.last (n + 1)))) _).trans
            (add_le_add (ih t) (hone _ _))
    have hκ : edist (T a) (T b) ≤ kobayashiEDist (d := 3 * g - 3) a b := by
      unfold kobayashiEDist
      refine le_iInf fun n => ?_
      unfold finiteChainEDist
      refine le_iInf fun s => le_iInf fun hs0 => le_iInf fun hs1 => ?_
      simpa only [hs0, hs1] using hchain n s
    have hT : T a = T b := edist_eq_zero.mp (le_antisymm (hκ.trans_eq hab) bot_le)
    have hF : F a = F b := cayleyHomeomorph.symm.injective hT
    have hχ : χ a = χ b := congrArg (fun z : 𝔻 => (z : ℂ)) hF
    exact hχsep hχ
  · rintro rfl
    exact kobayashiEDist_self (d := 3 * g - 3) a

/-- Finiteness and point separation of the real literal Kobayashi distance
hold in the same original Gamma QC topology and Bers complex atlas. -/
theorem gamma_kobayashiEDist_finite_and_toReal_eq_zero_iff :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    letI := R.t2Space
    letI := R.connectedSpace
    letI := R.compactSpace
    letI := gammaQCMetricSpace R hg hgenus hΓ hfree hp
    letI := gammaBersChartedSpace R hg hgenus hΓ hfree hp
    letI := gammaBers_isManifold R hg hgenus hΓ hfree hp
    (∀ a b : LiZhongQC.TeichGamma Γ, kobayashiEDist (d := 3 * g - 3) a b ≠ ⊤) ∧
      ∀ a b : LiZhongQC.TeichGamma Γ,
        (kobayashiEDist (d := 3 * g - 3) a b).toReal = 0 ↔ a = b := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := R.t2Space
  let := R.connectedSpace
  let := R.compactSpace
  let := gammaQCMetricSpace R hg hgenus hΓ hfree hp
  let := gammaBersChartedSpace R hg hgenus hΓ hfree hp
  let := gammaBers_isManifold R hg hgenus hΓ hfree hp
  let : ConnectedSpace (Set.range BC) := isConnected_iff_connectedSpace.mp
    (isConnected_range_bersCoordinates R hg hgenus hP hΓ hfree hp)
  let : ConnectedSpace (LiZhongQC.TeichGamma Γ) :=
    (gammaQCBersHomeomorph R hg hgenus hΓ hfree hp).connectedSpace_iff.mpr inferInstance
  refine ⟨fun a b => kobayashiEDist_ne_top (d := 3 * g - 3) a b, ?_⟩
  intro a b
  rw [ENNReal.toReal_eq_zero_iff,
    gamma_kobayashiEDist_eq_zero_iff R hg hgenus hΓ hp a b]
  simp only [kobayashiEDist_ne_top (d := 3 * g - 3) a b, or_false]

end LowDimensionalTopology.Geometry.Teichmuller.TeichmullerSpace
