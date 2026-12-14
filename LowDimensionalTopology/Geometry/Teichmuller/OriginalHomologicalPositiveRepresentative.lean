/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalPositiveSmoothMarking

/-! Positive smooth representatives of actual topological maps preserving
the original canonical complex homological orientations. The input map and
its genuine free homotopy class are retained. The proof uses the actual
Nielsen boundary map; a negative boundary lift is excluded by homological
orientation, rather than supplied with a local quadrilateral certificate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC TauCeti

/-- Homotopic homeomorphisms pull back the same actual homological
orientation on a compact connected surface. The maps need not be smooth. -/
theorem homologicalOrientation_comap_eq_of_homotopic_homeomorphs
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [ChartedSpace ℂ Y]
    (o : HomologicalOrientation Y ℂ 2) (f h : X ≃ₜ Y)
    (hh : ContinuousMap.Homotopic (ContinuousMap.ofClass f) (ContinuousMap.ofClass h)) :
    o.comap f.isOpenEmbedding = o.comap h.isOpenEmbedding := by
  let a := o.comap h.isOpenEmbedding
  let G := f.trans h.symm
  have hG : (ContinuousMap.id X).Homotopic (ContinuousMap.ofClass G) := by
    have H := (ContinuousMap.Homotopic.refl (ContinuousMap.ofClass h.symm)).comp hh.symm
    have hid : (ContinuousMap.ofClass h.symm).comp (ContinuousMap.ofClass h) = ContinuousMap.id X := by
      ext x
      exact h.symm_apply_apply x
    rw [hid] at H
    exact H
  have hd : a.degree a Complex.finrank_real_complex (ContinuousMap.ofClass G) = 1 := by
    obtain ⟨H⟩ := hG
    rw [← a.degree_eq_of_homotopy a Complex.finrank_real_complex Complex.finrank_real_complex
      H H.continuous.isProperMap, a.degree_id Complex.finrank_real_complex]
  have ha := Auxiliary.Topology.homologicalOrientation_comap_eq_of_degree_one
    a Complex.finrank_real_complex G hd
  calc
    o.comap f.isOpenEmbedding = (o.comap h.isOpenEmbedding).comap G.isOpenEmbedding := by
      rw [HomologicalOrientation.comap_comap]
      apply o.comap_congr
      funext x
      exact (h.apply_symm_apply (f x)).symm
    _ = o.comap h.isOpenEmbedding := ha

set_option maxHeartbeats 800000 in
/-- An actual original higher-genus homeomorphism preserving the canonical
complex homological orientations has a positive smooth representative on
its SAME original target and in its SAME actual free homotopy class. -/
theorem exists_positive_smooth_in_homotopy_class_of_homologicalOrientation
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (S : ClosedRiemannSurface Y)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g) (f : X ≃ₜ Y)
    (hor : let := R.t2Space
      let := S.t2Space
      let := R.toRiemannAtlas.toChartedSpace
      let := S.toRiemannAtlas.toChartedSpace
      S.toRiemannSurface.complexHomologicalOrientation.comap f.isOpenEmbedding =
        R.toRiemannSurface.complexHomologicalOrientation) :
    ∃ F : SmoothSurfaceEquiv R.toRiemannSurface S.toRiemannSurface,
      PreservesComplexOrientation R.toRiemannAtlas S.toRiemannAtlas F.toHomeomorph ∧
      ContinuousMap.Homotopic (ContinuousMap.ofClass f) (ContinuousMap.ofClass F.toHomeomorph) := by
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
  have hS : S.HasGenus g := ⟨f.symm.trans (Classical.choice hR)⟩
  obtain ⟨Γ₀, p₀, hΓ₀, hfree₀, hp₀⟩ := s22hg_exists_fuchsian_uniformization hg (R.hasSourceGenus hR)
  obtain ⟨Γ₁, p₁, hΓ₁, hfree₁, hp₁⟩ := s22hg_exists_fuchsian_uniformization hg (S.hasSourceGenus hS)
  obtain ⟨τ₁, hτ₁⟩ := hp₁.2.2.1 (f (p₀ UpperHalfPlane.I))
  obtain ⟨L, hL, _hLiftUnique⟩ := exists_lift hp₀ hp₁ f UpperHalfPlane.I τ₁ hτ₁
  obtain ⟨φ, hφ, hφc, hφbd⟩ :=
    exists_original_boundary_intertwiner hΓ₀ hfree₀ hp₀ hΓ₁ hfree₁ hp₁ hL
  rcases original_boundary_lift_dichotomy φ hφ hφc with hφpos | hφneg
  · exact exists_positive_smooth_of_original_boundary_intertwiner
      hp₀ hp₁ f L hL φ hφ hφc hφpos hφbd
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
    obtain ⟨F, hF, hh⟩ := exists_positive_smooth_of_original_boundary_intertwiner hp₀ hp₁ f' L' hL'
      (φ ∘ ψ) (hφ.comp hψ) (hφc.comp hψc) (hφneg.comp hψneg) hbd'
    have heq := homologicalOrientation_comap_eq_of_homotopic_homeomorphs
      S.toRiemannSurface.complexHomologicalOrientation f' F.toHomeomorph hh
    have hFco := SmoothSurfaceEquiv.comap_complexHomologicalOrientation
      (R := R.toRiemannSurface) (S := S.toRiemannSurface) F hF
    have heq' : S.toRiemannSurface.complexHomologicalOrientation.comap f'.isOpenEmbedding =
        R.toRiemannSurface.complexHomologicalOrientation := heq.trans hFco
    have hcomp :
        (S.toRiemannSurface.complexHomologicalOrientation.comap f.isOpenEmbedding).comap J.isOpenEmbedding =
          R.toRiemannSurface.complexHomologicalOrientation := by
      rw [HomologicalOrientation.comap_comap]
      exact heq'
    rw [hor] at hcomp
    exact False.elim (hJ hcomp)

/-- For a connected original reference, the prescribed map's positive
local homology action at ONE actual point suffices. No boundary-direction
or local-chart certificate is required elsewhere on the surface. -/
theorem exists_positive_smooth_in_homotopy_class_of_one_localOrientation
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (S : ClosedRiemannSurface Y)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g) (f : X ≃ₜ Y) (x : X)
    (hx : let := R.t2Space
      let := S.t2Space
      let := R.toRiemannAtlas.toChartedSpace
      let := S.toRiemannAtlas.toChartedSpace
      f.isOpenEmbedding.localOrientationEquiv x 2 (R.toRiemannSurface.complexHomologicalOrientation x) =
        S.toRiemannSurface.complexHomologicalOrientation (f x)) :
    ∃ F : SmoothSurfaceEquiv R.toRiemannSurface S.toRiemannSurface,
      PreservesComplexOrientation R.toRiemannAtlas S.toRiemannAtlas F.toHomeomorph ∧
      ContinuousMap.Homotopic (ContinuousMap.ofClass f) (ContinuousMap.ofClass F.toHomeomorph) := by
  let := R.t2Space
  let := S.t2Space
  let := R.connectedSpace
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  apply exists_positive_smooth_in_homotopy_class_of_homologicalOrientation R S hg hR f
  apply HomologicalOrientation.eq_of_apply_eq (x := x)
  apply (f.isOpenEmbedding.localOrientationEquiv x 2).injective
  rw [HomologicalOrientation.localOrientationEquiv_comap_apply]
  exact hx.symm

end LowDimensionalTopology.Geometry.Teichmuller
