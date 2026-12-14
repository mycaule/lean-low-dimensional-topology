/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteAnalyticLinearization
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! Invariant neighborhoods for finite analytic linearization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace LowDimensionalTopology.Geometry.Teichmuller.FiniteAnalytic

variable {G E : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A finite analytic action is holomorphically conjugate, on an invariant
open neighborhood of a common fixed point, to its actual derivative action. -/
theorem exists_invariant_analytic_linearization
    (F : G →* Equiv.Perm E) (U : Set E) (hU : IsOpen U) (p : E) (hp : p ∈ U)
    (hfix : ∀ g, F g p = p) (hhol : ∀ g, AnalyticOnNhd ℂ (F g) U) :
    ∃ e : OpenPartialHomeomorph E E,
      p ∈ e.source ∧ e.source ⊆ U ∧ e p = 0 ∧
      AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
      HasFDerivAt e (ContinuousLinearMap.id ℂ E) p ∧
      (∀ g x, x ∈ e.source → F g x ∈ e.source) ∧
      (∀ g x, e (F g x) = fderiv ℂ (F g) p (e x)) := by
  obtain ⟨e₀, hp₀, hz, _, ha, hi, hd, heq⟩ :=
    exists_local_linearization F p hfix (fun g => hhol g p hp)
  let W := (e₀.source ∩ e₀ ⁻¹' {y | AnalyticAt ℂ e₀.symm y}) ∩ U ∩
    {x | AnalyticAt ℂ e₀ x}
  have hW : IsOpen W := ((e₀.isOpen_inter_preimage (isOpen_analyticAt ℂ _)).inter hU).inter
    (isOpen_analyticAt ℂ _)
  have hpW : p ∈ W := ⟨⟨⟨hp₀, by simpa only [mem_preimage, mem_ofPred_eq, hz] using hi⟩, hp⟩, ha⟩
  let V := U ∩ ⋂ g : G, F g ⁻¹' W
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    apply inter_mem (hU.mem_nhds hx.1)
    apply Filter.iInter_mem.mpr
    intro g
    exact (hhol g x hx.1).continuousAt.preimage_mem_nhds
      (hW.mem_nhds (mem_iInter.mp hx.2 g))
  have hpV : p ∈ V := ⟨hp, mem_iInter.mpr (fun g => by simpa only [mem_preimage, hfix] using hpW)⟩
  have hVW {x : E} (hx : x ∈ V) : x ∈ W := by
    simpa only [mem_preimage, map_one, Equiv.Perm.one_apply] using mem_iInter.mp hx.2 1
  have hstable (g : G) {x : E} (hx : x ∈ V) : F g x ∈ V := by
    have hgW : F g x ∈ W := mem_iInter.mp hx.2 g
    refine ⟨hgW.1.2, mem_iInter.mpr (fun k => ?_)⟩
    have hkW := mem_iInter.mp hx.2 (k * g)
    simpa only [mem_preimage, map_mul, Equiv.Perm.mul_apply] using hkW
  let e := e₀.restrOpen V hV
  have hsW {x : E} (hx : x ∈ e.source) : x ∈ W := hVW hx.2
  refine ⟨e, ⟨hp₀, hpV⟩, (fun x hx => hx.2.1), hz, ?_, ?_, hd, ?_, ?_⟩
  · intro x hx
    exact (hsW hx).2
  · intro y hy
    have hx := hsW (e.map_target hy)
    have hxy : e₀ (e.symm y) = y := e.right_inv hy
    change AnalyticAt ℂ e₀.symm y
    have hian : AnalyticAt ℂ e₀.symm (e₀ (e.symm y)) := hx.1.1.2
    rwa [hxy] at hian
  · intro g x hx
    have hgV := hstable g hx.2
    exact ⟨(hVW hgV).1.1.1, hgV⟩
  · exact heq

end LowDimensionalTopology.Geometry.Teichmuller.FiniteAnalytic
