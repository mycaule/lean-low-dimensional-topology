module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredRawTransitions
public import Mathlib.Topology.Algebra.Module.Cardinality

/-! The actual measured raw charts form an oriented complex atlas across the finite singular set. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter Topology
open scoped Manifold ContDiff NNReal

namespace LowDimensionalTopology.Geometry.Teichmuller.Measured
open Surfaces LiZhongQC
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {F G : SingularMeasuredFoliation R}

theorem analyticOnNhd_of_finite_exceptional {Ω L : Set ℂ} {f : ℂ → ℂ}
    (hΩ : IsOpen Ω) (hL : L.Finite) (hf : ContinuousOn f Ω)
    (ha : ∀ z ∈ Ω, z ∉ L → AnalyticAt ℂ f z) : AnalyticOnNhd ℂ f Ω := by
  intro z hz
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hz)
  lift r to ℝ≥0 using hr.le
  exact (Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable hL.countable
    (hf.mono hsub) (fun w hw => (ha w (hsub (Metric.ball_subset_closedBall hw.1)) hw.2).differentiableAt)
    (by exact_mod_cast hr)).analyticAt

theorem raw_transition_analytic
    (hdc : ∀ p e d, ReadsPair F G p e → ReadsPair F G p d →
      SignedChange p e d (Homeomorph.refl X) 1 1)
    {e d : OpenPartialHomeomorph X ℂ}
    (he : e ∈ orientedRawCharts F G) (hd : d ∈ orientedRawCharts F G) :
    AnalyticOnNhd ℂ (e.symm.trans d) (e.symm.trans d).source := by
  obtain ⟨heRaw, hePos⟩ := rawCoefficient_spec he
  obtain ⟨hdRaw, hdPos⟩ := rawCoefficient_spec hd
  apply analyticOnNhd_of_finite_exceptional (e.symm.trans d).open_source
    (F.atlas.singular_finite.image e) (e.symm.trans d).continuousOn
  intro z hz hzL
  have hp : e.symm z ∈ e.source := e.map_target hz.1
  have hpd : e.symm z ∈ d.source := by simpa only [OpenPartialHomeomorph.symm_symm, mem_preimage] using hz.2
  have hreg : e.symm z ∉ F.atlas.singular := fun h => hzL ⟨e.symm z, h, e.right_inv hz.1⟩
  have hh := raw_transition_regular hdc heRaw hdRaw hePos hdPos hp hpd hreg
  simpa only [e.right_inv hz.1] using hh.1

def measuredRiemannAtlas (hc : HasRawCharts F G)
    (hdc : ∀ p e d, ReadsPair F G p e → ReadsPair F G p d →
      SignedChange p e d (Homeomorph.refl X) 1 1) : RiemannAtlas X where
  charts := orientedRawCharts F G
  cover := orientedRawCharts_cover hc
  compatible := fun _ he _ hd => raw_transition_analytic hdc he hd

def measuredClosedRiemannSurface (hc : HasRawCharts F G)
    (hdc : ∀ p e d, ReadsPair F G p e → ReadsPair F G p d →
      SignedChange p e d (Homeomorph.refl X) 1 1) : ClosedRiemannSurface X where
  toRiemannAtlas := measuredRiemannAtlas hc hdc
  t2Space := R.t2Space
  connectedSpace := R.connectedSpace
  compactSpace := R.compactSpace

theorem raw_coefficient_transition
    (hdc : ∀ p e d, ReadsPair F G p e → ReadsPair F G p d →
      SignedChange p e d (Homeomorph.refl X) 1 1)
    {e d : OpenPartialHomeomorph X ℂ}
    (he : e ∈ orientedRawCharts F G) (hd : d ∈ orientedRawCharts F G)
    (z : ℂ) (hz : z ∈ (e.symm.trans d).source) :
    rawCoefficient F G e z = rawCoefficient F G d ((e.symm.trans d) z) *
      deriv (e.symm.trans d : ℂ → ℂ) z ^ 2 := by
  obtain ⟨heRaw, hePos⟩ := rawCoefficient_spec he
  obtain ⟨hdRaw, hdPos⟩ := rawCoefficient_spec hd
  let A : ℂ → ℂ := e.symm.trans d
  have hA := raw_transition_analytic hdc he hd
  have hAt : AnalyticAt ℂ A z := hA z hz
  have hcont₁ : ContinuousAt (rawCoefficient F G e) z := (heRaw.1 z hz.1).continuousAt
  have hcont₂ : ContinuousAt (fun w => rawCoefficient F G d (A w) * deriv A w ^ 2) z := by
    apply ContinuousAt.mul
    · exact (hdRaw.1 (A z) ((e.symm.trans d).map_source hz).1).continuousAt.comp hAt.continuousAt
    · exact hAt.deriv.continuousAt.pow 2
  let L : Set ℂ := e '' F.atlas.singular
  have hL : L.Finite := F.atlas.singular_finite.image e
  have hcl : z ∈ closure Lᶜ := hL.countable.dense_compl ℂ z
  have : NeBot (𝓝[Lᶜ] z) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hEq : (rawCoefficient F G e) =ᶠ[𝓝[Lᶜ] z]
      (fun w => rawCoefficient F G d (A w) * deriv A w ^ 2) := by
    have hΩ : ∀ᶠ w in 𝓝[Lᶜ] z, w ∈ (e.symm.trans d).source :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds ((e.symm.trans d).open_source.mem_nhds hz)
    filter_upwards [self_mem_nhdsWithin, hΩ] with w hwL hw
    have hp : e.symm w ∈ e.source := e.map_target hw.1
    have hpd : e.symm w ∈ d.source := by
      simpa only [OpenPartialHomeomorph.symm_symm, mem_preimage] using hw.2
    have hreg : e.symm w ∉ F.atlas.singular := fun h => hwL ⟨e.symm w, h, e.right_inv hw.1⟩
    have hh := (raw_transition_regular hdc heRaw hdRaw hePos hdPos hp hpd hreg).2
    change rawCoefficient F G e w = rawCoefficient F G d (d (e.symm w)) *
      deriv (e.symm.trans d : ℂ → ℂ) w ^ 2
    simpa only [e.right_inv hw.1] using hh
  exact tendsto_nhds_unique ((hcont₁.tendsto.mono_left nhdsWithin_le_nhds).congr' hEq)
    (hcont₂.tendsto.mono_left nhdsWithin_le_nhds)

end LowDimensionalTopology.Geometry.Teichmuller.Measured
