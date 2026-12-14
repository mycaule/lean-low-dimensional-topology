/-
Copyright (c) 2026 Wu Xiaobin, the gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
The actual deck descent and homotopy assembly reuses Li-Zhong-QC-formalization,
commit 1c0d5473c020b66ed5106331a38a61536760b9b2. See THIRD_PARTY_NOTICES.md.
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.DECoverDescent
public import LowDimensionalTopology.Geometry.Surfaces.Topology.Genus.HandleGenusBridge

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Complex
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC
universe u v

/-- The actual Cayley-conjugate action of a real determinant-one matrix
on the ideal circle. -/
def originalRealSLBoundaryAction (γ : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Circle → Circle :=
  diskAutToCircle (fun z =>
      ((((γ 0 0 + γ 1 1 : ℝ) : ℂ) + ((γ 0 1 - γ 1 0 : ℝ) : ℂ) * I) * z +
        (((γ 0 0 - γ 1 1 : ℝ) : ℂ) - ((γ 0 1 + γ 1 0 : ℝ) : ℂ) * I)) /
      ((((γ 0 0 - γ 1 1 : ℝ) : ℂ) + ((γ 0 1 + γ 1 0 : ℝ) : ℂ) * I) * z +
        (((γ 0 0 + γ 1 1 : ℝ) : ℂ) - ((γ 0 1 - γ 1 0 : ℝ) : ℂ) * I)))
    (Or.inl (s24q_h_DM_isDiskAutPlus γ))

/-- The actual orientation-free Nielsen construction supplies an ideal
circle homeomorphism intertwining every actual deck correspondence of the
same whole lift. -/
theorem exists_original_boundary_intertwiner
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace ℂ X] [ChartedSpace ℂ Y]
    [T2Space X] [ConnectedSpace X] [CompactSpace X]
    [T2Space Y] [ConnectedSpace Y] [CompactSpace Y]
    {Γ₀ Γ₁ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    {p₀ : UpperHalfPlane → X} {p₁ : UpperHalfPlane → Y}
    (hΓ₀ : IsFuchsian Γ₀) (hfree₀ : ActsFreely Γ₀) (hp₀ : IsUniformization Γ₀ p₀)
    (hΓ₁ : IsFuchsian Γ₁) (hfree₁ : ActsFreely Γ₁) (hp₁ : IsUniformization Γ₁ p₁)
    {f : X ≃ₜ Y} {L : UpperHalfPlane ≃ₜ UpperHalfPlane} (hL : IsLift p₀ p₁ f L) :
    ∃ φ : Circle → Circle, Function.Bijective φ ∧ Continuous φ ∧
      ∀ γ δ : Matrix.SpecialLinearGroup (Fin 2) ℝ, γ ∈ Γ₀ →
        (∀ τ, L (γ • τ) = δ • L τ) →
          ∀ ζ, φ (originalRealSLBoundaryAction γ ζ) = originalRealSLBoundaryAction δ (φ ζ) := by
  obtain ⟨φ, hφ, hφc, _hlim, hbd⟩ := s24q_nb_extension hΓ₀ hfree₀ hp₀ hΓ₁ hfree₁ hp₁ hL
  refine ⟨φ, hφ, hφc, ?_⟩
  intro γ δ hγ hγδ ζ
  apply Subtype.ext
  exact hbd γ δ hγ hγδ ζ (originalRealSLBoundaryAction γ ζ) rfl

/-- Positive ideal-circle orientation, with the actual full deck
intertwining law, produces a positive smooth map on the unchanged surface
atlases in the actual input homeomorphism's homotopy class. No QC premise
or smoothing premise is supplied. -/
theorem exists_positive_smooth_of_original_boundary_intertwiner
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace ℂ X] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Y]
    [T2Space X] [ConnectedSpace X] [T2Space Y] [ConnectedSpace Y]
    {Γ₀ Γ₁ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
    {p₀ : UpperHalfPlane → X} {p₁ : UpperHalfPlane → Y}
    (hp₀ : IsUniformization Γ₀ p₀) (hp₁ : IsUniformization Γ₁ p₁)
    (f : X ≃ₜ Y) (L : UpperHalfPlane ≃ₜ UpperHalfPlane) (hL : IsLift p₀ p₁ f L)
    (φ : Circle → Circle) (hφ : Function.Bijective φ) (hφc : Continuous φ)
    (hor : HasIncreasingLift φ)
    (hbd : ∀ γ δ : Matrix.SpecialLinearGroup (Fin 2) ℝ, γ ∈ Γ₀ →
      (∀ τ, L (γ • τ) = δ • L τ) →
        ∀ ζ, φ (originalRealSLBoundaryAction γ ζ) = originalRealSLBoundaryAction δ (φ ζ)) :
    ∃ F : SmoothSurfaceEquiv (RiemannSurface.ofManifold X) (RiemannSurface.ofManifold Y),
      PreservesComplexOrientation (RiemannAtlas.ofManifold X)
        (RiemannAtlas.ofManifold Y) F.toHomeomorph ∧
      ContinuousMap.Homotopic (ContinuousMap.ofClass f) (ContinuousMap.ofClass F.toHomeomorph) := by
  obtain ⟨E, hE, hEreal, hInvreal, hj⟩ := de_upper_exists_smooth φ hφ hφc hor
  have hLE : ∀ γ δ : Matrix.SpecialLinearGroup (Fin 2) ℝ, γ ∈ Γ₀ →
      (∀ τ, L (γ • τ) = δ • L τ) → ∀ τ, E (γ • τ) = δ • E τ := by
    intro γ δ hγ hγδ
    apply s24q_de_equivariant hφ hφc hE
    intro ζ ζ' hζ'
    have heq : ζ' = originalRealSLBoundaryAction γ ζ := Subtype.ext hζ'
    rw [heq]
    exact congrArg Subtype.val (hbd γ δ hγ hγδ ζ)
  have h₀₁ : ∀ γ ∈ Γ₀, ∃ δ ∈ Γ₁, ∀ τ, E (γ • τ) = δ • E τ := by
    intro γ hγ
    obtain ⟨δ, hδ, hγδ⟩ := h23l_deck hp₀ hp₁ hL hγ
    exact ⟨δ, hδ, hLE γ δ hγ hγδ⟩
  have h₁₀ : ∀ δ ∈ Γ₁, ∃ γ ∈ Γ₀, ∀ τ, E (γ • τ) = δ • E τ := by
    intro δ hδ
    obtain ⟨γ, hγ, hγδ⟩ := s24q_deck_surj hp₀ hp₁ hL hδ
    exact ⟨γ, hγ, hLE γ δ hγ hγδ⟩
  obtain ⟨q, hq⟩ := s24q_descend hp₀ hp₁ E h₀₁ h₁₀
  obtain ⟨F, hF, hFpos⟩ := uniformization_smooth_descent_ofManifold
    hp₀ hp₁ E q hq hEreal hInvreal hj
  refine ⟨F, hFpos, ?_⟩
  rw [hF]
  apply (thm23_1_homotopy_iff hp₀ hp₁ f q hL hq).2
  refine ⟨1, Γ₁.one_mem, ?_⟩
  intro γ hγ τ
  obtain ⟨δ, _hδ, hγδ⟩ := h23l_deck hp₀ hp₁ hL hγ
  have hE' := hLE γ δ hγ hγδ
  rw [one_smul, inv_one, one_smul, hγδ, hE', Homeomorph.apply_symm_apply,
    Homeomorph.apply_symm_apply]

/-- The negative circle-lift branch. It is produced by the circle
homeomorphism dichotomy, not assumed for a surface map. -/
def HasDecreasingCircleLift (φ : Circle → Circle) : Prop :=
  ∃ h : ℝ → ℝ, StrictAnti h ∧ (∀ t : ℝ, h (t + 2 * Real.pi) = h t - 2 * Real.pi) ∧
    ∀ t : ℝ, ((φ (Circle.exp t) : Circle) : ℂ) = Complex.exp (h t * Complex.I)

/-- Every actual ideal-circle homeomorphism has exactly one of the two
possible lift directions. -/
theorem original_boundary_lift_dichotomy
    (φ : Circle → Circle) (hφ : Function.Bijective φ) (hc : Continuous φ) :
    HasIncreasingLift φ ∨ HasDecreasingCircleLift φ := by
  obtain ⟨h, hm, he⟩ := CircleLift.exists_strictMono_lift φ hφ hc
  rcases hm with ⟨hm, hp⟩ | ⟨hm, hp⟩
  · exact Or.inl ⟨h, hm, hp, he⟩
  · exact Or.inr ⟨h, hm, hp, he⟩

/-- Two actual negative circle lifts compose to a positive circle lift. -/
theorem HasDecreasingCircleLift.comp {φ ψ : Circle → Circle}
    (hφ : HasDecreasingCircleLift φ) (hψ : HasDecreasingCircleLift ψ) :
    HasIncreasingLift (φ ∘ ψ) := by
  obtain ⟨a, ha, hap, hae⟩ := hφ
  obtain ⟨b, hb, hbp, hbe⟩ := hψ
  refine ⟨a ∘ b, (fun _ _ h => ha (hb h)), ?_, ?_⟩
  · intro t
    change a (b (t + 2 * Real.pi)) = a (b t) + 2 * Real.pi
    rw [hbp]
    have h := hap (b t - 2 * Real.pi)
    rw [sub_add_cancel] at h
    linarith
  · intro t
    have hb' : ψ (Circle.exp t) = Circle.exp (b t) := Subtype.ext (hbe t)
    change (φ (ψ (Circle.exp t)) : ℂ) = _
    rw [hb']
    exact hae (b t)

end LowDimensionalTopology.Geometry.Teichmuller
