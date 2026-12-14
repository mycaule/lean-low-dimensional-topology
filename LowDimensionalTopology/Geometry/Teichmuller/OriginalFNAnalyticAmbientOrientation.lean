/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPositiveAmbientChart
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNRelativeSeamCoordinates

/-! Actual analytic seam sheets preserve the original complex local
orientations in positive ambient coordinates. A source need not be connected:
the proof uses its open connected component at the selected point and cancels
the unchanged source inclusion afterwards. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces TauCeti

private def ambientPartialOrientationEquiv
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space X] [T1Space Y]
    (e : OpenPartialHomeomorph X Y) (x : X) (hx : x ∈ e.source) :
    LocalOrientation X x 2 ≃ LocalOrientation Y (e x) 2 :=
  (e.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hx⟩ 2).symm.trans
    (e.isOpenEmbedding_restrict.localOrientationEquiv ⟨x, hx⟩ 2)

set_option backward.isDefEq.respectTransparency false in
private theorem ambientPartialOrientationEquiv_sheet
    {X Y U : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U]
    [T1Space X] [T1Space Y] [T1Space U]
    (e : OpenPartialHomeomorph X Y) (j : U → X) (hj : IsOpenEmbedding j)
    (he : ∀ u, j u ∈ e.source) (u : U) (ω : LocalOrientation U u 2) :
    let hq : IsOpenEmbedding (e ∘ j) := by
      let a : U → e.source := fun u => ⟨j u, he u⟩
      have ha : IsOpenEmbedding a := IsOpenEmbedding.of_comp a
        e.open_source.isOpenEmbedding_subtypeVal hj
      exact e.isOpenEmbedding_restrict.comp ha
    ambientPartialOrientationEquiv e (j u) (he u)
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
private theorem ambientPartialOrientationEquiv_trans
    {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [T1Space X] [T1Space Y] [T1Space Z]
    (e : OpenPartialHomeomorph X Y) (f : OpenPartialHomeomorph Y Z)
    (x : X) (hx : x ∈ (e.trans f).source) (ω : LocalOrientation X x 2) :
    ambientPartialOrientationEquiv (e.trans f) x hx ω =
      ambientPartialOrientationEquiv f (e x) hx.2
        (ambientPartialOrientationEquiv e x hx.1 ω) := by
  let U := (e.trans f).source
  let u : U := ⟨x, hx⟩
  have hi := (e.trans f).open_source.isOpenEmbedding_subtypeVal
  let η := (hi.localOrientationEquiv u 2).symm ω
  let j : U → Y := fun z => e z.val
  have hj : IsOpenEmbedding j := by
    let a : U → e.source := fun z => ⟨z.val, z.property.1⟩
    have ha : IsOpenEmbedding a := IsOpenEmbedding.of_comp a
      e.open_source.isOpenEmbedding_subtypeVal hi
    exact e.isOpenEmbedding_restrict.comp ha
  have h₀ := ambientPartialOrientationEquiv_sheet (e.trans f)
    Subtype.val hi (fun z : U => z.property) u η
  have h₁ := ambientPartialOrientationEquiv_sheet e
    Subtype.val hi (fun z : U => z.property.1) u η
  have h₂ := ambientPartialOrientationEquiv_sheet f j hj
    (fun z : U => z.property.2) u η
  simp only [η, Equiv.apply_symm_apply] at h₀ h₁
  change ambientPartialOrientationEquiv (e.trans f) x hx ω = _ at h₀
  change ambientPartialOrientationEquiv e x hx.1 ω =
    hj.localOrientationEquiv u 2 η at h₁
  rw [← h₁] at h₂
  exact h₀.trans h₂.symm

set_option backward.isDefEq.respectTransparency false in
private theorem ambientPartialOrientationEquiv_symm_positive
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space X] [T1Space Y]
    (e : OpenPartialHomeomorph X Y)
    (ωX : ∀ x : X, LocalOrientation X x 2) (ωY : ∀ y : Y, LocalOrientation Y y 2)
    (y : Y) (hy : y ∈ e.target)
    (hp : ambientPartialOrientationEquiv e (e.symm y) (e.map_target hy)
      (ωX (e.symm y)) = ωY (e (e.symm y))) :
    ambientPartialOrientationEquiv e.symm y hy (ωY y) = ωX (e.symm y) := by
  let U := e.target
  let u : U := ⟨y, hy⟩
  have hi := e.open_target.isOpenEmbedding_subtypeVal
  let η := (hi.localOrientationEquiv u 2).symm (ωY y)
  let j : U → X := fun z => e.symm z.val
  have hj : IsOpenEmbedding j := e.symm.isOpenEmbedding_restrict
  have hh := ambientPartialOrientationEquiv_sheet e j hj
    (fun z => e.map_target z.property) u η
  have hgeneric (q : U → Y) (hq : IsOpenEmbedding q) (heq : q = Subtype.val) :
      hq.localOrientationEquiv u 2 η = ωY (q u) := by
    subst q
    exact Equiv.apply_symm_apply _ _
  have heq : e ∘ j = (Subtype.val : U → Y) := funext fun z : U => e.right_inv z.property
  have hq : IsOpenEmbedding (e ∘ j) := heq.symm ▸ hi
  have hh' := hgeneric _ hq heq
  change ambientPartialOrientationEquiv e (e.symm y) (e.map_target hy)
    (hj.localOrientationEquiv u 2 η) = _ at hh
  change hj.localOrientationEquiv u 2 η = ωX (e.symm y)
  apply (ambientPartialOrientationEquiv e (e.symm y) (e.map_target hy)).injective
  exact (hh.trans hh').trans hp.symm

set_option backward.isDefEq.respectTransparency false in
/-- Restriction-analyticity on the actual source gives the positive actual
local map, even when that source has several connected components. -/
theorem analyticPartialHomeomorph_localOrientation_complex
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : RiemannSurface X) (S : RiemannSurface Y)
    (e : OpenPartialHomeomorph X Y)
    (ha : RiemannAnalyticMap
      (R.toRiemannAtlas.liftLocalHomeomorph (Subtype.val : e.source → X)
        e.open_source.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      S.toRiemannAtlas (fun x : e.source => e x.val)) (x : e.source) :
    let := R.t2Space
    let := S.t2Space
    let := R.toRiemannAtlas.toChartedSpace
    let := S.toRiemannAtlas.toChartedSpace
    e.isOpenEmbedding_restrict.localOrientationEquiv x 2
      ((e.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv x 2).symm
        (R.complexHomologicalOrientation x.val)) =
      S.complexHomologicalOrientation (e x.val) := by
  let := R.t2Space
  let := S.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.locallyPathConnectedSpace
  let U := connectedComponentIn e.source x.val
  have hU : IsOpen U := e.open_source.connectedComponentIn
  have hxU : x.val ∈ U := mem_connectedComponentIn x.property
  have hsub : U ⊆ e.source := connectedComponentIn_subset _ _
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp
    (isConnected_connectedComponentIn_iff.mpr x.property)
  let T : RiemannSurface U := {
    toRiemannAtlas := R.toRiemannAtlas.liftLocalHomeomorph (Subtype.val : U → X)
      hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    t2Space := inferInstance
    connectedSpace := inferInstance }
  let j : U → e.source := fun u => ⟨u.val, hsub u.property⟩
  have hj : IsOpenEmbedding j := IsOpenEmbedding.of_comp j
    e.open_source.isOpenEmbedding_subtypeVal hU.isOpenEmbedding_subtypeVal
  have hja : RiemannAnalyticMap T.toRiemannAtlas
      (R.toRiemannAtlas.liftLocalHomeomorph (Subtype.val : e.source → X)
        e.open_source.isOpenEmbedding_subtypeVal.isLocalHomeomorph) j :=
    RiemannAnalyticMap.liftLocalHomeomorph (Subtype.val : U → X)
      (Subtype.val : e.source → X) hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph
      e.open_source.isOpenEmbedding_subtypeVal.isLocalHomeomorph
      id j (RiemannAnalyticMap.id R.toRiemannAtlas) hj.continuous (fun _ => rfl)
  have hia := R.toRiemannAtlas.liftLocalHomeomorph_projection_analytic
    (Subtype.val : U → X) hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hea : RiemannAnalyticMap T.toRiemannAtlas S.toRiemannAtlas
      (fun u : U => e u.val) := ha.comp hja
  have he : IsOpenEmbedding (fun u : U => e u.val) :=
    e.isOpenEmbedding_restrict.comp hj
  let u : U := ⟨x.val, hxU⟩
  have hio := analyticOpenEmbedding_localOrientation_complex T R
    Subtype.val hia hU.isOpenEmbedding_subtypeVal u
  have heo := analyticOpenEmbedding_localOrientation_complex T S
    (fun u : U => e u.val) hea he u
  have hlocal := ambientPartialOrientationEquiv_sheet e Subtype.val
    hU.isOpenEmbedding_subtypeVal (fun z : U => hsub z.property) u
    (T.complexHomologicalOrientation u)
  rw [hio] at hlocal
  exact hlocal.trans heo

set_option backward.isDefEq.respectTransparency false in
/-- The same restriction-analytic seam map in its same two positive
ambient coordinates preserves the canonical complex local generator. -/
theorem standardAmbientSeamChange_localOrientation_complex
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : RiemannSurface X) (S : RiemannSurface Y)
    (Φ : OpenPartialHomeomorph X ℂ) (Ψ : OpenPartialHomeomorph Y ℂ)
    (e : OpenPartialHomeomorph X Y)
    (ha : RiemannAnalyticMap
      (R.toRiemannAtlas.liftLocalHomeomorph (Subtype.val : e.source → X)
        e.open_source.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      S.toRiemannAtlas (fun x : e.source => e x.val))
    (hΦ : PositiveRiemannAmbientChart R Φ) (hΨ : PositiveRiemannAmbientChart S Ψ)
    (x : ℂ) (hx : x ∈ (standardAmbientSeamChange Φ Ψ e).source) :
    partialHomeomorphLocalOrientationEquiv (standardAmbientSeamChange Φ Ψ e) x hx
      (complexStandardLocalOrientation x) =
      complexStandardLocalOrientation (standardAmbientSeamChange Φ Ψ e x) := by
  let := R.t2Space
  let := S.t2Space
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  have hΦi : ambientPartialOrientationEquiv Φ.symm x hx.1
      (complexStandardLocalOrientation x) =
      R.complexHomologicalOrientation (Φ.symm x) :=
    ambientPartialOrientationEquiv_symm_positive Φ R.complexHomologicalOrientation
      complexStandardLocalOrientation x hx.1 (hΦ ⟨Φ.symm x, Φ.map_target hx.1⟩)
  have he := analyticPartialHomeomorph_localOrientation_complex R S e ha
    ⟨Φ.symm x, hx.2.1⟩
  change ambientPartialOrientationEquiv e (Φ.symm x) hx.2.1
    (R.complexHomologicalOrientation (Φ.symm x)) =
    S.complexHomologicalOrientation (e (Φ.symm x)) at he
  change ambientPartialOrientationEquiv (Φ.symm.trans (e.trans Ψ)) x hx
    (complexStandardLocalOrientation x) = _
  rw [ambientPartialOrientationEquiv_trans, hΦi,
    ambientPartialOrientationEquiv_trans, he]
  exact hΨ ⟨e (Φ.symm x), hx.2.2⟩

end LowDimensionalTopology.Geometry.Teichmuller
