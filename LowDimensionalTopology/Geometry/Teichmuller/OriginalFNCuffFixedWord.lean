/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses Wu Xiaobin's Li-Zhong-QC-formalization, fixed commit
1c0d5473c020b66ed5106331a38a61536760b9b2 (Apache-2.0), through its public
free-homotopy and covering-loop interfaces; see THIRD_PARTY_NOTICES.md.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FixedSourceLoopWordCovers
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalWordDeck
public import LowDimensionalTopology.Statements.Teichmuller.OriginalFNTwistPhaseAnalytic

/-!
# One fixed original word covers the entire original cuff

An oriented free homotopy transports the full covering relation without
changing the deck matrix: a deck translate of the actual target lift
removes the conjugation in its endpoint monodromy.  Thus each reference
cuff has one source word, chosen independently of every marked target,
that covers the entire actual target cuff in every compatible realization.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation

/-- The SAME actual deck transformation covers every loop in its
oriented free homotopy class, after translating the target lift.  No
primitive root or replacement deck element is selected. -/
theorem covers_of_oriented_free_homotopy
    {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)} {p : ℍ → X}
    (hp : LiZhongQC.IsUniformization Γ p)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hAΓ : A ∈ Γ)
    {α β : LiZhongQC.Loop X} (hcov : LiZhongQC.Covers p A α)
    (hfree : LiZhongQC.FreelyHomotopic α β) : LiZhongQC.Covers p A β := by
  obtain ⟨_B, _hBΓ, c, hc, hcp, _hperiod⟩ := LiZhongQC.s30a_exists_covers hp β
  let d : C(I, ℍ) :=
    ⟨fun u => c u, hc.comp_continuous continuous_subtype_val (fun u => u.property)⟩
  have hd (u : I) : p (d u) = β.2 u :=
    (hcp u u.property).trans (Path.extend_extends' β.2 u)
  obtain ⟨C, hCΓ, hend⟩ := LiZhongQC.s30a_fh_fwd hp hAΓ hcov hfree d hd
  refine ⟨fun t => C⁻¹ • c t, (continuous_const_smul C⁻¹).comp_continuousOn hc, ?_, ?_⟩
  · intro t ht
    rw [LiZhongQC.s30a_p_smul hp (Γ.inv_mem hCΓ)]
    exact hcp t ht
  · change C⁻¹ • d 1 = A • (C⁻¹ • d 0)
    rw [hend]
    simp only [mul_smul, inv_smul_smul]

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}

/-- For each original reference cuff one fixed word covers the FULL
actual target cuff at every canonical marked target and every compatible
actual realization.  The prescribed oriented class is retained. -/
theorem OriginalFNRealization.exists_fixed_cuff_word_covers
    (D₀ : OriginalFNRealization M inc) (hg : 1 < g) (e : X ≃ₜ PolygonQuotient g)
    (j : Fin (3 * g - 3)) :
    ∃ w : FreeGroup (StandardLabels g),
      ∀ (m : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e m)
        (D : OriginalFNRealization P.model inc) (_t : OriginalFNMarkedTransport D₀ m D),
        LiZhongQC.Covers P.model.halfPlaneCover
          (FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) w)
          (D.cuff j).toLoop := by
  obtain ⟨β, w, _hβ, hw⟩ := fixedSourceLoop_word_covers_freeClass R hg e (D₀.cuff j).toLoop
  refine ⟨w, ?_⟩
  intro m P D t
  let := m.surface.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := P.model.exists_halfPlaneCover_uniformization
  let A := FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) w
  have hAΓ : A ∈ Γ := (hΓ A).mpr (canonicalWord_preserves_halfPlaneCover P w)
  obtain ⟨hcov, hfree⟩ := hw m P
  exact covers_of_oriented_free_homotopy hp A hAΓ hcov
    (LiZhongQC.s30b_fh_trans (LiZhongQC.s30b_fh_symm hfree) (t.cuff_orientation j))

end LowDimensionalTopology.Geometry.Teichmuller
