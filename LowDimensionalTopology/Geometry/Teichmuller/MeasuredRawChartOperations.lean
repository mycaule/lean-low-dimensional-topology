module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredNaturalChartData
public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredChartOrientation

/-! Restriction and complex reflection preserve the actual measured raw charts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter Topology
open scoped ComplexConjugate Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller.Measured
open Surfaces
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {F G : SingularMeasuredFoliation R}

theorem ReadsPair.of_eq {p : X} {e d : OpenPartialHomeomorph X ℂ}
    (he : ReadsPair F G p e) (hd : p ∈ d.source) (heq : ∀ x, d x = e x) :
    ReadsPair F G p d := by
  obtain ⟨_, U, hU, hF, hG⟩ := he
  refine ⟨hd, U, hU, ?_, ?_⟩
  · simpa only [heq] using hF
  · simpa only [heq] using hG

theorem ReadsPair.of_conj {p : X} {e d : OpenPartialHomeomorph X ℂ}
    (he : ReadsPair F G p e) (hd : p ∈ d.source) (heq : ∀ x, d x = conj (e x)) :
    ReadsPair F G p d := by
  obtain ⟨_, U, hU, hF, hG⟩ := he
  refine ⟨hd, U, hU, ?_, ?_⟩
  · simpa only [heq, Complex.conj_re] using hF
  · apply hG.congr
    intro x _ y _
    simp only [heq, Complex.conj_im, neg_sub_neg, abs_sub_comm]

theorem RawChart.restrOpen {e : OpenPartialHomeomorph X ℂ} {Q : ℂ → ℂ}
    (he : RawChart F G e Q) (U : Set X) (hU : IsOpen U) :
    RawChart F G (e.restrOpen U hU) Q := by
  refine ⟨fun z hz => he.1 z hz.1, ?_, ?_⟩
  · intro x hx
    exact he.2.1 x hx.1
  · intro x hx hreg
    obtain ⟨g, hg, ha, hsq⟩ := he.2.2 x hx.1 hreg
    refine ⟨g, hg.of_eq ?_ (fun _ => rfl), ha, hsq⟩
    exact ⟨hx, hg.1.2⟩

/-- Ordinary complex reflection of the full local coefficient. -/
def reflectFunction (Q : ℂ → ℂ) : ℂ → ℂ := fun z => conj (Q (conj z))

theorem analyticAt_reflectFunction {Q : ℂ → ℂ} {z : ℂ} (hQ : AnalyticAt ℂ Q (conj z)) :
    AnalyticAt ℂ (reflectFunction Q) z := by
  have hd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (reflectFunction Q) w := by
    filter_upwards [Complex.continuous_conj.continuousAt.tendsto.eventually
      hQ.eventually_analyticAt] with w hw
    change DifferentiableAt ℂ (fun x => conj (Q (conj x))) w
    simpa only [Function.comp_def, conj_conj] using hw.differentiableAt.conj_conj
  obtain ⟨U, hU, hsub⟩ := eventually_iff_exists_mem.mp hd
  exact (show DifferentiableOn ℂ (reflectFunction Q) U from
    fun w hw => (hsub w hw).differentiableWithinAt).analyticAt hU

theorem deriv_reflectFunction {Q : ℂ → ℂ} {z : ℂ} (hQ : DifferentiableAt ℂ Q (conj z)) :
    deriv (reflectFunction Q) z = conj (deriv Q (conj z)) := by
  change deriv (fun x => conj (Q (conj x))) z = _
  simpa only [Function.comp_def, conj_conj] using hQ.hasDerivAt.conj_conj.deriv

theorem RawChart.conj {e : OpenPartialHomeomorph X ℂ} {Q : ℂ → ℂ}
    (he : RawChart F G e Q) :
    RawChart F G (e.transHomeomorph Complex.conjCLE.toHomeomorph) (reflectFunction Q) := by
  let J := Complex.conjCLE.toHomeomorph
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    apply analyticAt_reflectFunction
    exact he.1 (conj z) hz
  · intro x hx
    change reflectFunction Q (conj (e x)) = 0 ↔ x ∈ F.atlas.singular
    simpa only [reflectFunction, conj_conj, map_eq_zero] using he.2.1 x hx
  · intro x hx hreg
    obtain ⟨g, hg, ha, hsq⟩ := he.2.2 x hx hreg
    let d := (J.toOpenPartialHomeomorph.trans g).transHomeomorph J
    have hgsource : e x ∈ g.source := by
      simpa only [OpenPartialHomeomorph.symm_symm, mem_preimage] using hg.1.2
    have hsource : x ∈ ((e.transHomeomorph J).trans d).source := by
      refine ⟨hx, ?_⟩
      change conj (e x) ∈ (univ : Set ℂ) ∧ conj (conj (e x)) ∈ g.source
      exact ⟨mem_univ _, by simpa only [conj_conj] using hgsource⟩
    have heq : ∀ y, ((e.transHomeomorph J).trans d) y = conj ((e.trans g) y) := by
      intro y
      change conj (g (conj (conj (e y)))) = conj (g (e y))
      rw [conj_conj]
    refine ⟨d, hg.of_conj hsource heq, ?_, ?_⟩
    · change AnalyticAt ℂ (reflectFunction g) (conj (e x))
      apply analyticAt_reflectFunction
      simpa only [conj_conj] using ha
    · have ht : Tendsto conj (𝓝 (conj (e x))) (𝓝 (e x)) := by
        simpa only [conj_conj] using Complex.continuous_conj.tendsto (conj (e x))
      filter_upwards [ht.eventually hsq, ht.eventually ha.eventually_analyticAt] with z hz hza
      change deriv (reflectFunction g) z ^ 2 = reflectFunction Q z
      rw [deriv_reflectFunction hza.differentiableAt, ← map_pow, hz]
      rfl

end LowDimensionalTopology.Geometry.Teichmuller.Measured
