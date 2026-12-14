/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Surfaces.Topology.UnitCircleCayleyOrientation
/-! Actual local-orientation composition and inversion for open partial
homeomorphisms, with their original source inclusions retained. Cayley
normalization supplies its own positive coordinate and target-rotation signs. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces
open TauCeti

/-- The actual ambient local-orientation equivalence of an open partial
homeomorphism, retaining its genuine source inclusion. -/
def partialHomeomorphLocalOrientationEquiv (e : OpenPartialHomeomorph ℂ ℂ)
    (x : ℂ) (hx : x ∈ e.source) : LocalOrientation ℂ x 2 ≃ LocalOrientation ℂ (e x) 2 :=
  (e.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hx⟩ 2).symm.trans
    (e.isOpenEmbedding_restrict.localOrientationEquiv ⟨x, hx⟩ 2)

set_option backward.isDefEq.respectTransparency false in
/-- Local orientation on any actual smaller sheet agrees with that of
the unchanged whole partial homeomorphism. -/
theorem partialHomeomorphLocalOrientationEquiv_sheet
    (e : OpenPartialHomeomorph ℂ ℂ) {U : Type} [TopologicalSpace U] [T1Space U]
    (j : U → ℂ) (hj : IsOpenEmbedding j) (he : ∀ u, j u ∈ e.source)
    (u : U) (ω : LocalOrientation U u 2) :
    let hq : IsOpenEmbedding (e ∘ j) := by
      let a : U → e.source := fun u => ⟨j u, he u⟩
      have ha : IsOpenEmbedding a := IsOpenEmbedding.of_comp a
        e.open_source.isOpenEmbedding_subtypeVal hj
      exact e.isOpenEmbedding_restrict.comp ha
    partialHomeomorphLocalOrientationEquiv e (j u) (he u)
      (hj.localOrientationEquiv u 2 ω) = hq.localOrientationEquiv u 2 ω := by
  let a : U → e.source := fun u => ⟨j u, he u⟩
  have hi := e.open_source.isOpenEmbedding_subtypeVal
  have ha : IsOpenEmbedding a := IsOpenEmbedding.of_comp a hi hj
  have heq : hj.localOrientationEquiv u 2 =
      (ha.localOrientationEquiv u 2).trans (hi.localOrientationEquiv (a u) 2) := by
    rw [IsOpenEmbedding.localOrientationEquiv_trans]
  rw [heq]
  change e.isOpenEmbedding_restrict.localOrientationEquiv (a u) 2
    ((hi.localOrientationEquiv (a u) 2).symm
      (hi.localOrientationEquiv (a u) 2 (ha.localOrientationEquiv u 2 ω))) = _
  rw [Equiv.symm_apply_apply]
  change ((ha.localOrientationEquiv u 2).trans
    (e.isOpenEmbedding_restrict.localOrientationEquiv (a u) 2)) ω = _
  rw [IsOpenEmbedding.localOrientationEquiv_trans]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual ambient equivalence composes through the same original
point and actual common open source. -/
theorem partialHomeomorphLocalOrientationEquiv_trans
    (e f : OpenPartialHomeomorph ℂ ℂ) (x : ℂ) (hx : x ∈ (e.trans f).source)
    (ω : LocalOrientation ℂ x 2) :
    partialHomeomorphLocalOrientationEquiv (e.trans f) x hx ω =
      partialHomeomorphLocalOrientationEquiv f (e x) hx.2
        (partialHomeomorphLocalOrientationEquiv e x hx.1 ω) := by
  let U := (e.trans f).source
  let u : U := ⟨x, hx⟩
  have hi := (e.trans f).open_source.isOpenEmbedding_subtypeVal
  let η := (hi.localOrientationEquiv u 2).symm ω
  let j : U → ℂ := fun z => e z.val
  have hj : IsOpenEmbedding j := by
    let a : U → e.source := fun z => ⟨z.val, z.property.1⟩
    have ha : IsOpenEmbedding a := IsOpenEmbedding.of_comp a
      e.open_source.isOpenEmbedding_subtypeVal hi
    exact e.isOpenEmbedding_restrict.comp ha
  have h₀ := partialHomeomorphLocalOrientationEquiv_sheet (e.trans f)
    Subtype.val hi (fun z : U => z.property) u η
  have h₁ := partialHomeomorphLocalOrientationEquiv_sheet e
    Subtype.val hi (fun z : U => z.property.1) u η
  have h₂ := partialHomeomorphLocalOrientationEquiv_sheet f j hj
    (fun z : U => z.property.2) u η
  simp only [η, Equiv.apply_symm_apply] at h₀ h₁
  change partialHomeomorphLocalOrientationEquiv (e.trans f) x hx ω = _ at h₀
  change partialHomeomorphLocalOrientationEquiv e x hx.1 ω =
    hj.localOrientationEquiv u 2 η at h₁
  rw [← h₁] at h₂
  exact h₀.trans h₂.symm


set_option backward.isDefEq.respectTransparency false in
/-- Positive actual local orientation is preserved by taking the same
partial inverse, using its genuine target as its source. -/
theorem partialHomeomorphLocalOrientationEquiv_symm_positive
    (e : OpenPartialHomeomorph ℂ ℂ) (y : ℂ) (hy : y ∈ e.target)
    (hp : partialHomeomorphLocalOrientationEquiv e (e.symm y) (e.map_target hy)
      (complexStandardLocalOrientation (e.symm y)) =
        complexStandardLocalOrientation (e (e.symm y))) :
    partialHomeomorphLocalOrientationEquiv e.symm y hy (complexStandardLocalOrientation y) =
      complexStandardLocalOrientation (e.symm y) := by
  let U := e.target
  let u : U := ⟨y, hy⟩
  have hi := e.open_target.isOpenEmbedding_subtypeVal
  let η := (hi.localOrientationEquiv u 2).symm (complexStandardLocalOrientation y)
  let j : U → ℂ := fun z => e.symm z.val
  have hj : IsOpenEmbedding j := e.symm.isOpenEmbedding_restrict
  have hh := partialHomeomorphLocalOrientationEquiv_sheet e j hj
    (fun z => e.map_target z.property) u η
  have hgeneric (q : U → ℂ) (hq : IsOpenEmbedding q) (heq : q = Subtype.val) :
      hq.localOrientationEquiv u 2 η = complexStandardLocalOrientation (q u) := by
    subst q
    exact Equiv.apply_symm_apply _ _
  have heq : e ∘ j = (Subtype.val : U → ℂ) := funext fun z : U => e.right_inv z.property
  have hq : IsOpenEmbedding (e ∘ j) := heq.symm ▸ hi
  have hh' := hgeneric _ hq heq
  change partialHomeomorphLocalOrientationEquiv e (e.symm y) (e.map_target hy)
    (hj.localOrientationEquiv u 2 η) = _ at hh
  change hj.localOrientationEquiv u 2 η = complexStandardLocalOrientation (e.symm y)
  apply (partialHomeomorphLocalOrientationEquiv e (e.symm y) (e.map_target hy)).injective
  exact (hh.trans hh').trans hp.symm

set_option backward.isDefEq.respectTransparency false in
/-- For a genuine whole homeomorphism this is exactly its existing actual
local orientation equivalence. -/
theorem partialHomeomorphLocalOrientationEquiv_homeomorph
    (H : ℂ ≃ₜ ℂ) (x : ℂ) (ω : LocalOrientation ℂ x 2) :
    partialHomeomorphLocalOrientationEquiv H.toOpenPartialHomeomorph x (mem_univ x) ω =
      H.isOpenEmbedding.localOrientationEquiv x 2 ω := by
  have hi := (isOpen_univ : IsOpen (univ : Set ℂ)).isOpenEmbedding_subtypeVal
  let u : (univ : Set ℂ) := ⟨x, mem_univ x⟩
  change (H.isOpenEmbedding.comp hi).localOrientationEquiv u 2
    ((hi.localOrientationEquiv u 2).symm ω) = _
  rw [← IsOpenEmbedding.localOrientationEquiv_trans hi H.isOpenEmbedding]
  change H.isOpenEmbedding.localOrientationEquiv x 2
    (hi.localOrientationEquiv u 2 ((hi.localOrientationEquiv u 2).symm ω)) = _
  rw [Equiv.apply_symm_apply]

/-- The original plane's canonical complex orientation is its actual
identity-chart local generator. -/
theorem complexPlane_complexHomologicalOrientation_eq_standard (z : ℂ) :
    complexPlaneRiemannSurface.complexHomologicalOrientation z = complexStandardLocalOrientation z := by
  let := complexPlaneRiemannSurface.toRiemannAtlas.toChartedSpace
  rw [complexPlaneRiemannSurface.complexHomologicalOrientation_apply]
  have he : chartAt ℂ z = OpenPartialHomeomorph.refl ℂ := chart_mem_atlas ℂ z
  simp only [he, complexStandardLocalOrientation]

/-- Every actual nonzero complex rotation and scaling carries the same
standard local generator positively. -/
theorem complex_mulLeft_localOrientation (a : ℂ) (ha : a ≠ 0) (x : ℂ) :
    partialHomeomorphLocalOrientationEquiv (Homeomorph.mulLeft₀ a ha).toOpenPartialHomeomorph x
      (mem_univ x) (complexStandardLocalOrientation x) =
      complexStandardLocalOrientation (a * x) := by
  have hanalytic : RiemannAnalyticMap complexPlaneRiemannSurface.toRiemannAtlas
      complexPlaneRiemannSurface.toRiemannAtlas (fun z : ℂ => a * z) :=
    riemannAnalyticMap_of_contMDiff_ofManifold (contMDiff_const.mul contMDiff_id)
  have hh := analyticOpenEmbedding_localOrientation_complex complexPlaneRiemannSurface
    complexPlaneRiemannSurface (fun z : ℂ => a * z) hanalytic
    (Homeomorph.mulLeft₀ a ha).isOpenEmbedding x
  rw [complexPlane_complexHomologicalOrientation_eq_standard,
    complexPlane_complexHomologicalOrientation_eq_standard] at hh
  rw [partialHomeomorphLocalOrientationEquiv_homeomorph]
  exact hh


/-- The inverse actual Cayley chart preserves the same standard local
generator on its whole genuine target. -/
theorem unitCircleCayleyChart_symm_localOrientation (x : ℂ)
    (hx : x ∈ unitCircleCayleyChart.target) :
    partialHomeomorphLocalOrientationEquiv unitCircleCayleyChart.symm x hx
      (complexStandardLocalOrientation x) =
      complexStandardLocalOrientation (unitCircleCayleyChart.symm x) := by
  apply partialHomeomorphLocalOrientationEquiv_symm_positive unitCircleCayleyChart x hx
  exact unitCircleCayleyChart_localOrientation
    ⟨unitCircleCayleyChart.symm x, unitCircleCayleyChart.map_target hx⟩

set_option backward.isDefEq.respectTransparency false in
/-- Actual Cayley normalization retains a positive local generator from
its SAME actual middle map. Both Cayley maps and the real target rotation
supply their own positive signs, rather than receiving certificates. -/
theorem cayleyNormalizedPartialChange_localOrientation
    (F : OpenPartialHomeomorph ℂ ℂ) (a : ℂ) (ha : a ≠ 0) (x : ℂ)
    (hx : x ∈ (unitCircleCayleyChart.symm.trans
      (F.trans ((Homeomorph.mulLeft₀ a ha).toOpenPartialHomeomorph.trans unitCircleCayleyChart))).source)
    (hF : partialHomeomorphLocalOrientationEquiv F (unitCircleCayleyChart.symm x) hx.2.1
      (complexStandardLocalOrientation (unitCircleCayleyChart.symm x)) =
      complexStandardLocalOrientation (F (unitCircleCayleyChart.symm x))) :
    partialHomeomorphLocalOrientationEquiv
      (unitCircleCayleyChart.symm.trans
        (F.trans ((Homeomorph.mulLeft₀ a ha).toOpenPartialHomeomorph.trans unitCircleCayleyChart))) x hx
      (complexStandardLocalOrientation x) =
      complexStandardLocalOrientation
        (unitCircleCayleyChart (a * F (unitCircleCayleyChart.symm x))) := by
  rw [partialHomeomorphLocalOrientationEquiv_trans,
    unitCircleCayleyChart_symm_localOrientation x hx.1,
    partialHomeomorphLocalOrientationEquiv_trans, hF,
    partialHomeomorphLocalOrientationEquiv_trans, complex_mulLeft_localOrientation]
  exact unitCircleCayleyChart_localOrientation
    ⟨a * F (unitCircleCayleyChart.symm x), hx.2.2.2⟩

end LowDimensionalTopology.Geometry.Surfaces
