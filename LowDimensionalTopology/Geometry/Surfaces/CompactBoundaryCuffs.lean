/-
Copyright (c) 2026 MohammadTaghi Hajiaghayi and Mahdi JafariRaviz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MohammadTaghi Hajiaghayi, Mahdi JafariRaviz
-/

/- Modified by Lean Pool contributors for the Lean 4.36 port. -/

/- Adapted from LeanPool/lean-pool, LeanPool/GraphMinor/Surface/Cuffs.lean
at dfedc5af120a65cceeb2fc10f2f6c3973ab085fe. Restrict compactness to the
boundary and use the local half-space atlas directly. -/
module
public import LowDimensionalTopology.External.LeanPool.GraphMinor.Surface.Cuffs

/-! Finitely many circular cuffs on a possibly noncompact surface with compact boundary. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LowDimensionalTopology.Geometry.Surfaces
open GraphMinor.Surface Set Topology Metric

/-- In a half-space atlas, compactness of the boundary suffices for the cuff theorem. -/
theorem cuffs_of_compact_boundary (S : Type*) [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] (hcpt : IsCompact (bd S)) :
    (cuffs S).Finite ∧ ∀ C ∈ cuffs S, IsOArc C := by
  classical
  have hman (x : S) : IsManifoldPoint x := by
    let e := chartAt (EuclideanHalfSpace 2) x
    exact ⟨e.source, e.target, e.open_source, e.open_target,
      mem_chart_source (EuclideanHalfSpace 2) x, ⟨e.toHomeomorphSourceTarget⟩⟩
  have hcl := isClosed_bd S
  constructor
  · have hchart : ∀ x : bd S, ∃ W : Set S, IsOpen W ∧ x.1 ∈ W ∧
        W ∩ bd S ⊆ connectedComponentIn (bd S) x.1 := by
      rintro ⟨x, hx⟩
      obtain ⟨ψ, W, hc, -, hW, hxW, he, hsub⟩ := exists_boundary_chart (hman x) hx
      refine ⟨W, hW, hxW, ?_⟩
      rw [← he]
      have hmem : x ∈ ψ '' Ioo (-1) 1 := he ▸ ⟨hxW, hx⟩
      exact ((isPreconnected_Ioo).image ψ (hc.mono Ioo_subset_Icc_self)).subset_connectedComponentIn
        hmem ((image_mono Ioo_subset_Icc_self).trans hsub)
    choose W hWo hxW hWsub using hchart
    obtain ⟨t, ht⟩ := hcpt.elim_finite_subcover (fun x => W x) (fun x => hWo x)
      (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxW _⟩)
    refine (t.finite_toSet.image fun x => connectedComponentIn (bd S) x.1).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hxt, hyW⟩ := mem_iUnion₂.mp (ht hy)
    exact ⟨x, hxt, connectedComponentIn_eq (hWsub x ⟨hyW, hy⟩)⟩
  · rintro _ ⟨x, hx, rfl⟩
    set C := connectedComponentIn (bd S) x with hC
    have hxC : x ∈ C := mem_connectedComponentIn hx
    have hCsub : C ⊆ bd S := connectedComponentIn_subset _ _
    have hCcl : IsClosed C := by
      refine isClosed_of_closure_subset ?_
      exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure hxC) (closure_minimal hCsub hcl)
    have : CompactSpace C := isCompact_iff_compactSpace.mp
      (hcpt.of_isClosed_subset hCcl hCsub)
    have : ConnectedSpace C := isConnected_iff_connectedSpace.mp ⟨⟨x, hxC⟩,
      isPreconnected_connectedComponentIn⟩
    refine exists_homeomorph_circle fun y => ?_
    obtain ⟨ψ, W, hc, hi, hW, hyW, he, hsub⟩ := exists_boundary_chart (hman y.1) (hCsub y.2)
    have hIcc : ψ '' Icc (-1) 1 ⊆ C := by
      obtain ⟨s, hs, hse⟩ : y.1 ∈ ψ '' Ioo (-1) 1 := he ▸ ⟨hyW, hCsub y.2⟩
      have h1 : IsPreconnected (ψ '' Icc (-1) 1) := isPreconnected_Icc.image ψ hc
      have h2 := h1.subset_connectedComponentIn ⟨s, Ioo_subset_Icc_self hs, hse⟩ hsub
      have h3 : connectedComponentIn (bd S) y.1 = C := (connectedComponentIn_eq y.2).symm
      rwa [h3] at h2
    have hm1 : (-1 : ℝ) ≤ 1 := by norm_num
    let cl : ℝ → ℝ := fun s => (projIcc (-1) 1 hm1 s).1
    have hcl1 : ∀ s, cl s ∈ Icc (-1 : ℝ) 1 := fun s => (projIcc (-1) 1 hm1 s).2
    have hcl2 : ∀ s ∈ Icc (-1 : ℝ) 1, cl s = s := fun s hs => by
      change (projIcc (-1) 1 hm1 s).1 = s
      rw [projIcc_of_mem hm1 hs]
    have hclc : Continuous cl := continuous_subtype_val.comp continuous_projIcc
    let χ : ℝ → C := fun s => ⟨ψ (cl s), hIcc (mem_image_of_mem ψ (hcl1 s))⟩
    refine ⟨χ, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact (Continuous.subtype_mk (hc.comp_continuous hclc hcl1) _).continuousOn
    · intro s hs s' hs' he
      have h1 : ψ (cl s) = ψ (cl s') := congrArg Subtype.val he
      rw [hcl2 s hs, hcl2 s' hs'] at h1
      exact hi hs hs' h1
    · have heq : χ '' Ioo (-1) 1 = Subtype.val ⁻¹' W := by
        ext p
        constructor
        · rintro ⟨s, hs, rfl⟩
          have h1 : ψ s ∈ ψ '' Ioo (-1) 1 := mem_image_of_mem ψ hs
          rw [he] at h1
          change ψ (cl s) ∈ W
          rw [hcl2 s (Ioo_subset_Icc_self hs)]
          exact h1.1
        · intro hp
          have h1 : p.1 ∈ ψ '' Ioo (-1) 1 := by
            rw [he]
            exact ⟨hp, hCsub p.2⟩
          obtain ⟨s, hs, hse⟩ := h1
          refine ⟨s, hs, Subtype.ext ?_⟩
          change ψ (cl s) = p.1
          rw [hcl2 s (Ioo_subset_Icc_self hs), hse]
      rw [heq]
      exact hW.preimage continuous_subtype_val
    · have h1 : y.1 ∈ ψ '' Ioo (-1) 1 := by
        rw [he]
        exact ⟨hyW, hCsub y.2⟩
      obtain ⟨s, hs, hse⟩ := h1
      refine ⟨s, hs, Subtype.ext ?_⟩
      change ψ (cl s) = y.1
      rw [hcl2 s (Ioo_subset_Icc_self hs), hse]

end LowDimensionalTopology.Geometry.Surfaces
