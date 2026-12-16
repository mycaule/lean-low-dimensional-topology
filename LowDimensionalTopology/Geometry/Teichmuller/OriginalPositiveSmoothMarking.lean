/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalHandleReflection
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalDEBoundaryPositive
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.Closed
public import LowDimensionalTopology.Geometry.Teichmuller.Marking

/-! Positive smooth markings between the original higher-genus closed
surfaces. An arbitrary actual handle homeomorphism supplies its Nielsen
boundary map. A genuine orientation-reversing handle reflection corrects
the negative boundary branch. Douady--Earle descent then gives the actual
positive smooth map, without a QC or smooth-markability premise. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

set_option maxHeartbeats 800000 in
/-- Two original closed surfaces of the same higher genus admit an actual
positive smooth equivalence in their unchanged complex atlases. Its map is
produced here, rather than supplied by a smoothing or classification field. -/
theorem higher_genus_exists_positive_smooth_equiv
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (S : ClosedRiemannSurface Y)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g) (hS : S.HasGenus g) :
    ∃ F : SmoothSurfaceEquiv R.toRiemannSurface S.toRiemannSurface,
      PreservesComplexOrientation R.toRiemannAtlas S.toRiemannAtlas F.toHomeomorph := by
  let := R.t2Space
  let := S.t2Space
  let := R.compactSpace
  let := S.compactSpace
  let := R.connectedSpace
  let := S.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  let := S.toRiemannAtlas.isManifold
  obtain ⟨Γ₀, p₀, hΓ₀, hfree₀, hp₀⟩ := s22hg_exists_fuchsian_uniformization hg (R.hasSourceGenus hR)
  obtain ⟨Γ₁, p₁, hΓ₁, hfree₁, hp₁⟩ := s22hg_exists_fuchsian_uniformization hg (S.hasSourceGenus hS)
  let f : X ≃ₜ Y := (Classical.choice hR).trans (Classical.choice hS).symm
  obtain ⟨τ₁, hτ₁⟩ := hp₁.2.2.1 (f (p₀ UpperHalfPlane.I))
  obtain ⟨L, hL, _hLiftUnique⟩ := exists_lift hp₀ hp₁ f UpperHalfPlane.I τ₁ hτ₁
  obtain ⟨φ, hφ, hφc, hφbd⟩ :=
    exists_original_boundary_intertwiner hΓ₀ hfree₀ hp₀ hΓ₁ hfree₁ hp₁ hL
  rcases original_boundary_lift_dichotomy φ hφ hφc with hφpos | hφneg
  · obtain ⟨F, hF, _hh⟩ := exists_positive_smooth_of_original_boundary_intertwiner
      hp₀ hp₁ f L hL φ hφ hφc hφpos hφbd
    exact ⟨F, hF⟩
  · obtain ⟨J, hJ⟩ := R.exists_orientation_reversing_homeomorph (by omega : 0 < g) hR
    obtain ⟨τ₂, hτ₂⟩ := hp₀.2.2.1 (J (p₀ UpperHalfPlane.I))
    obtain ⟨K, hK, _hKUnique⟩ := exists_lift hp₀ hp₀ J UpperHalfPlane.I τ₂ hτ₂
    obtain ⟨ψ, hψ, hψc, hψbd⟩ :=
      exists_original_boundary_intertwiner hΓ₀ hfree₀ hp₀ hΓ₀ hfree₀ hp₀ hK
    have hψnot : ¬ HasIncreasingLift ψ := by
      intro hψpos
      obtain ⟨F, hF, hh⟩ := exists_positive_smooth_of_original_boundary_intertwiner
        hp₀ hp₀ J K hK ψ hψ hψc hψpos hψbd
      exact R.not_homotopic_positive_smooth_of_orientation_reversing J hJ F hF hh
    have hψneg : HasDecreasingCircleLift ψ :=
      (original_boundary_lift_dichotomy ψ hψ hψc).resolve_left hψnot
    let L' := K.trans L
    let f' := J.trans f
    have hL' : IsLift p₀ p₁ f' L' := by
      intro τ
      change p₁ (L (K τ)) = f (J (p₀ τ))
      rw [hL, hK]
    have hbd' : ∀ γ δ : Matrix.SpecialLinearGroup (Fin 2) ℝ, γ ∈ Γ₀ →
        (∀ τ, L' (γ • τ) = δ • L' τ) →
          ∀ ζ, (φ ∘ ψ) (originalRealSLBoundaryAction γ ζ) =
            originalRealSLBoundaryAction δ ((φ ∘ ψ) ζ) := by
      intro γ δ hγ hγδ ζ
      obtain ⟨η, hη, hγη⟩ := h23l_deck hp₀ hp₀ hK hγ
      have hηδ : ∀ τ, L (η • τ) = δ • L τ := by
        intro τ
        calc
          L (η • τ) = L (K (γ • K.symm τ)) := by rw [hγη, K.apply_symm_apply]
          _ = δ • L (K (K.symm τ)) := hγδ (K.symm τ)
          _ = δ • L τ := by rw [K.apply_symm_apply]
      change φ (ψ (originalRealSLBoundaryAction γ ζ)) = originalRealSLBoundaryAction δ (φ (ψ ζ))
      rw [hψbd γ η hγ hγη ζ]
      exact hφbd η δ hη hηδ (ψ ζ)
    obtain ⟨F, hF, _hh⟩ := exists_positive_smooth_of_original_boundary_intertwiner hp₀ hp₁ f' L' hL'
      (φ ∘ ψ) (hφ.comp hψ) (hφc.comp hψc) (hφneg.comp hψneg) hbd'
    exact ⟨F, hF⟩

end LowDimensionalTopology.Geometry.Teichmuller
