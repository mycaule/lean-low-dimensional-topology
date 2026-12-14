/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticCoverLocalOrientation

/-! Cancel the actual local covering sheets in a commuting square. A
topological lift of an orientation-preserving map preserves the canonical
complex local orientations; no derivative of the lift is requested.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open TauCeti

set_option backward.isDefEq.respectTransparency false in
/-- An actual homeomorphism covering an orientation-preserving map through
analytic local covers preserves the actual canonical local generators. -/
theorem coverLift_localOrientationEquiv_complex
    {E₀ E₁ X₀ X₁ : Type} [TopologicalSpace E₀] [TopologicalSpace E₁]
    [TopologicalSpace X₀] [TopologicalSpace X₁]
    (R₀ : RiemannSurface E₀) (R₁ : RiemannSurface E₁)
    (S₀ : RiemannSurface X₀) (S₁ : RiemannSurface X₁)
    {p₀ : E₀ → X₀} {p₁ : E₁ → X₁}
    (ha₀ : RiemannAnalyticMap R₀.toRiemannAtlas S₀.toRiemannAtlas p₀)
    (ha₁ : RiemannAnalyticMap R₁.toRiemannAtlas S₁.toRiemannAtlas p₁)
    (hp₀ : IsLocalHomeomorph p₀) (hp₁ : IsLocalHomeomorph p₁)
    (f : X₀ ≃ₜ X₁) (F : E₀ ≃ₜ E₁)
    (hsquare : ∀ z, p₁ (F z) = f (p₀ z))
    (hf : let := S₀.t2Space
          let := S₁.t2Space
          let := S₀.toRiemannAtlas.toChartedSpace
          let := S₁.toRiemannAtlas.toChartedSpace
          ∀ x, f.isOpenEmbedding.localOrientationEquiv x 2
            (S₀.complexHomologicalOrientation x) = S₁.complexHomologicalOrientation (f x))
    (x : E₀) :
    let := R₀.t2Space
    let := R₁.t2Space
    let := R₀.toRiemannAtlas.toChartedSpace
    let := R₁.toRiemannAtlas.toChartedSpace
    F.isOpenEmbedding.localOrientationEquiv x 2 (R₀.complexHomologicalOrientation x) =
      R₁.complexHomologicalOrientation (F x) := by
  let := R₀.t2Space
  let := R₁.t2Space
  let := S₀.t2Space
  let := S₁.t2Space
  let := R₀.toRiemannAtlas.toChartedSpace
  let := R₁.toRiemannAtlas.toChartedSpace
  let := S₀.toRiemannAtlas.toChartedSpace
  let := S₁.toRiemannAtlas.toChartedSpace
  obtain ⟨e₀, hx₀, he₀⟩ := hp₀ x
  obtain ⟨e₁, hx₁, he₁⟩ := hp₁ (F x)
  let U := e₀.source ∩ F ⁻¹' e₁.source
  have hU : IsOpen U := e₀.open_source.inter (e₁.open_source.preimage F.continuous)
  let u : U := ⟨x, hx₀, hx₁⟩
  let i₀ : U → E₀ := Subtype.val
  let i₁ : e₁.source → E₁ := Subtype.val
  let a : U → e₀.source := fun z => ⟨z.val, z.property.1⟩
  let b : U → e₁.source := fun z => ⟨F z.val, z.property.2⟩
  have hi₀ : IsOpenEmbedding i₀ := hU.isOpenEmbedding_subtypeVal
  have hi₁ : IsOpenEmbedding i₁ := e₁.open_source.isOpenEmbedding_subtypeVal
  have ha : IsOpenEmbedding a := IsOpenEmbedding.of_comp a
    e₀.open_source.isOpenEmbedding_subtypeVal hi₀
  have hb : IsOpenEmbedding b := IsOpenEmbedding.of_comp b hi₁
    (F.isOpenEmbedding.comp hi₀)
  let q₀ : U → X₀ := fun z => p₀ z.val
  let q₁ : e₁.source → X₁ := fun z => p₁ z.val
  have hq₀ : IsOpenEmbedding q₀ := by
    simpa only [q₀, he₀, Function.comp_def, Set.domRestrict, a] using
      e₀.isOpenEmbedding_restrict.comp ha
  have hq₁ : IsOpenEmbedding q₁ := by
    convert e₁.isOpenEmbedding_restrict using 1
    funext z
    exact congrFun he₁ z.val
  let ω := (hi₀.localOrientationEquiv u 2).symm (R₀.complexHomologicalOrientation x)
  have h₀ : hq₀.localOrientationEquiv u 2 ω = S₀.complexHomologicalOrientation (p₀ x) :=
    analyticLocalHomeomorph_restrict_localOrientation R₀ S₀ ha₀ hp₀ hU hq₀ u
  have h₁ := analyticLocalHomeomorph_restrict_localOrientation R₁ S₁ ha₁ hp₁
    e₁.open_source hq₁ (b u)
  have heq : q₁ ∘ b = f ∘ q₀ := funext fun z => hsquare z.val
  have hboth : (hq₁.comp hb).localOrientationEquiv u 2 ω =
      S₁.complexHomologicalOrientation ((q₁ ∘ b) u) := by
    have hgeneric (q : U → X₁) (hq : IsOpenEmbedding q) (he : q = f ∘ q₀) :
        hq.localOrientationEquiv u 2 ω = S₁.complexHomologicalOrientation (q u) := by
      subst q
      rw [← IsOpenEmbedding.localOrientationEquiv_trans hq₀ f.isOpenEmbedding]
      change f.isOpenEmbedding.localOrientationEquiv (p₀ x) 2
        (hq₀.localOrientationEquiv u 2 ω) = S₁.complexHomologicalOrientation (f (p₀ x))
      rw [h₀]
      exact hf (p₀ x)
    exact hgeneric _ _ heq
  have hbω : hb.localOrientationEquiv u 2 ω =
      (hi₁.localOrientationEquiv (b u) 2).symm
        (R₁.complexHomologicalOrientation (F x)) := by
    apply (hq₁.localOrientationEquiv (b u) 2).injective
    rw [← Equiv.trans_apply, IsOpenEmbedding.localOrientationEquiv_trans]
    exact hboth.trans h₁.symm
  have hfinal := congrArg (hi₁.localOrientationEquiv (b u) 2) hbω
  rw [Equiv.apply_symm_apply, ← Equiv.trans_apply,
    IsOpenEmbedding.localOrientationEquiv_trans] at hfinal
  change (F.isOpenEmbedding.comp hi₀).localOrientationEquiv u 2 ω = _ at hfinal
  rw [← IsOpenEmbedding.localOrientationEquiv_trans hi₀ F.isOpenEmbedding] at hfinal
  change F.isOpenEmbedding.localOrientationEquiv x 2
    (hi₀.localOrientationEquiv u 2 ω) = _ at hfinal
  simpa only [ω, Equiv.apply_symm_apply] using hfinal

end LowDimensionalTopology.Geometry.Surfaces
