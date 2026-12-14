/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.AnnulusSubband

/-! Full ambient Dehn twists depend, up to homotopy and sign, only on
the actual core trace. Two arbitrary closed annular charts are compared
through a smaller annulus contained in both open annular interiors. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces

/-- A homotopy between homeomorphisms gives a homotopy between their
inverses by composing with the two fixed inverse homeomorphisms. -/
theorem homotopic_homeomorph_symm
    {X : Type*} [TopologicalSpace X] {f g : X ≃ₜ X}
    (h : ContinuousMap.Homotopic (ContinuousMap.ofClass f) (ContinuousMap.ofClass g)) :
    ContinuousMap.Homotopic (ContinuousMap.ofClass f.symm) (ContinuousMap.ofClass g.symm) := by
  have hc := (ContinuousMap.Homotopic.refl (ContinuousMap.ofClass f.symm)).comp
    (h.symm.comp (ContinuousMap.Homotopic.refl (ContinuousMap.ofClass g.symm)))
  have h₁ : (ContinuousMap.ofClass f.symm).comp
      ((ContinuousMap.ofClass g).comp (ContinuousMap.ofClass g.symm)) =
      ContinuousMap.ofClass f.symm :=
    ContinuousMap.ext fun x => congrArg f.symm (g.apply_symm_apply x)
  have h₂ : (ContinuousMap.ofClass f.symm).comp
      ((ContinuousMap.ofClass f).comp (ContinuousMap.ofClass g.symm)) =
      ContinuousMap.ofClass g.symm :=
    ContinuousMap.ext fun x => f.symm_apply_apply (g.symm x)
  rwa [h₁, h₂] at hc

/-- Two actual embedded closed annuli with the same core trace give
homotopic ambient full twists, allowing the inverse sign. The circle
parameters and the core heights may be different. -/
theorem dehnAmbientHomeomorph_homotopic_or_symm_of_core_trace_eq
    {X : Type} [TopologicalSpace X]
    (A B : Circle × I → X) (hA : Topology.IsClosedEmbedding A)
    (hB : Topology.IsClosedEmbedding B)
    (hAo : IsOpen (A '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (hBo : IsOpen (B '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (a b : I) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (hb : 0 < (b : ℝ) ∧ (b : ℝ) < 1)
    (hcore : range (fun s => A (s, a)) = range (fun s => B (s, b))) :
    ContinuousMap.Homotopic (ContinuousMap.ofClass (dehnAmbientHomeomorph A hA hAo))
      (ContinuousMap.ofClass (dehnAmbientHomeomorph B hB hBo)) ∨
    ContinuousMap.Homotopic (ContinuousMap.ofClass (dehnAmbientHomeomorph A hA hAo))
      (ContinuousMap.ofClass (dehnAmbientHomeomorph B hB hBo).symm) := by
  have hcoreB : range (fun s => A (s, a)) ⊆
      B '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} := by
    rw [hcore]
    rintro _ ⟨s, rfl⟩
    exact ⟨(s, b), hb, rfl⟩
  obtain ⟨c, d, h0c, hca, had, hd1, hsubB⟩ :=
    exists_annulus_subband_in_open A hA a ha _ hBo hcoreB
  have hcd : c < d := hca.trans had
  let A' : Circle × I → X := A ∘ annulusSubband c d
  have hA' : Topology.IsClosedEmbedding A' :=
    hA.comp (annulusSubband_isClosedEmbedding c d hcd)
  have hA'o : IsOpen (A' '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}) :=
    annulusSubband_open_interior A hA hAo c d h0c hcd hd1
  have hsubA : range A' ⊆ A '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} := by
    rintro _ ⟨p, rfl⟩
    refine ⟨annulusSubband c d p, ?_, rfl⟩
    rw [mem_ofPred_eq, annulusSubband_height]
    change (c : ℝ) < (d : ℝ) at hcd
    constructor <;> nlinarith [p.2.property.1, p.2.property.2]
  obtain ⟨u, hu, humap⟩ := annulusSubband_exists_parameter c d hcd a hca.le had.le
  have huI : 0 < (u : ℝ) ∧ (u : ℝ) < 1 := by
    rw [hu]
    change (c : ℝ) < (a : ℝ) at hca
    change (a : ℝ) < (d : ℝ) at had
    have hdpos : 0 < (d : ℝ) - (c : ℝ) := by linarith
    exact ⟨div_pos (sub_pos.mpr hca) hdpos, (div_lt_one hdpos).mpr (by linarith)⟩
  have htrace : range (fun s => A' (s, u)) = range (fun s => A (s, a)) := by
    congr 1
    funext s
    exact congrArg A (humap s)
  have hsmallA := dehnAmbientHomeomorph_homotopic_or_symm_of_range_subset
    A' A hA' hA hA'o hAo hsubA u a huI ha htrace
  have hsmallB := dehnAmbientHomeomorph_homotopic_or_symm_of_range_subset
    A' B hA' hB hA'o hBo hsubB u b huI hb (htrace.trans hcore)
  rcases hsmallA with hpos | hneg
  · rcases hsmallB with hBpos | hBneg
    · exact Or.inl (hpos.symm.trans hBpos)
    · exact Or.inr (hpos.symm.trans hBneg)
  · rcases hsmallB with hBpos | hBneg
    · right
      simpa only [Homeomorph.symm_symm] using
        homotopic_homeomorph_symm (hneg.symm.trans hBpos)
    · left
      simpa only [Homeomorph.symm_symm] using
        homotopic_homeomorph_symm (hneg.symm.trans hBneg)

end LowDimensionalTopology.Geometry.Surfaces
