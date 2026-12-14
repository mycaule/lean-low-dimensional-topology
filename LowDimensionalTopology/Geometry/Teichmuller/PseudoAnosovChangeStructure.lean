/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.PseudoAnosov
public import LowDimensionalTopology.Geometry.Teichmuller.Marking

/-! Transport a pseudo-Anosov pair along a change of complex structure preserving the smooth identity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal


universe u v
variable {X : Type u} [TopologicalSpace X] {R S : ClosedRiemannSurface X}

namespace SmoothAtlasTransfer

theorem pull_chart {Y : Type v} [TopologicalSpace Y] {T : ClosedRiemannSurface Y}
    (e : SmoothSurfaceEquiv R.toRiemannSurface T.toRiemannSurface)
    {c : OpenPartialHomeomorph Y ℂ} (hc : IsRealSmoothFoliationChart T c) :
    IsRealSmoothFoliationChart R (e.toHomeomorph.toOpenPartialHomeomorph.trans c) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := T.toRiemannAtlas.toChartedSpace
  exact ⟨hc.1.comp' e.contMDiff.contMDiffOn, e.symm.contMDiff.contMDiffOn.comp' hc.2⟩

theorem chart (e : SmoothSurfaceEquiv R.toRiemannSurface S.toRiemannSurface)
    (he : e.toHomeomorph = Homeomorph.refl X)
    {c : OpenPartialHomeomorph X ℂ} (hc : IsRealSmoothFoliationChart S c) :
    IsRealSmoothFoliationChart R c := by
  have h := pull_chart e hc
  rw [he] at h
  simpa [IsRealSmoothFoliationChart, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.trans_target] using h

variable (e : SmoothSurfaceEquiv R.toRiemannSurface S.toRiemannSurface)
    (he : e.toHomeomorph = Homeomorph.refl X)

include he in
theorem prong {C : Set (OpenPartialHomeomorph X ℂ)}
    {m : ℕ} {s : ℂ} {c : OpenPartialHomeomorph X ℂ} {p : X}
    (h : MatchesProngModel S C m s c p) :
    MatchesProngModel R C m s c p := ⟨chart e he h.1, h.2⟩

def atlas (A : SingularFoliationAtlas S) : SingularFoliationAtlas R where
  singular := A.singular
  singular_finite := A.singular_finite
  charts := A.charts
  chart_regular := A.chart_regular
  chart_smooth c hc := chart e he (A.chart_smooth c hc)
  cover := A.cover
  compatible := A.compatible
  prongs := by
    intro p hp
    obtain ⟨m, hm, c, hc, hp'⟩ := A.prongs p hp
    exact ⟨m, hm, c, hc, prong e he hp'⟩

variable {A : SingularFoliationAtlas S}

def up (a : (atlas e he A).TransverseArc) : A.TransverseArc :=
  ⟨a.curve, a.isEmbedding, a.regular, a.crosses⟩

def down (a : A.TransverseArc) : (atlas e he A).TransverseArc :=
  ⟨a.curve, a.isEmbedding, a.regular, a.crosses⟩

def foliation (F : SingularMeasuredFoliation S) : SingularMeasuredFoliation R where
  atlas := atlas e he F.atlas
  transverse :=
    { measure := fun a => F.transverse.measure (up e he a)
      finite := fun a => F.transverse.finite (up e he a)
      reparametrize := fun a b => F.transverse.reparametrize (up e he a) (up e he b)
      subarc := fun a b => F.transverse.subarc (up e he a) (up e he b)
      holonomy := by
        intro a b H hH
        refine F.transverse.holonomy (up e he a) (up e he b) H ⟨?_, hH.2⟩
        intro s
        obtain ⟨γ, hγ⟩ := hH.1 s
        exact ⟨up e he γ, hγ⟩ }

variable {F G : SingularMeasuredFoliation S}

theorem nondegenerate (hn : F.IsNondegenerate) : (foliation e he F).IsNondegenerate :=
  fun a => hn (up e he a)

theorem transverse (h : AreTransverseMeasuredFoliations F G) :
    AreTransverseMeasuredFoliations (foliation e he F) (foliation e he G) := by
  refine ⟨h.1, ?_, ?_⟩
  · intro p hp
    obtain ⟨a, ha, b, hb, c, hc, hx⟩ := h.2.1 p hp
    exact ⟨a, ha, b, hb, c, chart e he hc, hx⟩
  · intro p hp
    obtain ⟨m, hm, c, hc, ha, hb⟩ := h.2.2 p hp
    exact ⟨m, hm, c, hc, prong e he ha, prong e he hb⟩

theorem homothety {f : X ≃ₜ X} {c : ℝ} (h : IsMeasuredFoliationHomothety F f c) :
    IsMeasuredFoliationHomothety (foliation e he F) f c := by
  obtain ⟨hc, hs, hp, h₁, h₂, hμ⟩ := h
  refine ⟨hc, hs, hp, ?_, ?_, fun a b => hμ (up e he a) (up e he b)⟩
  · intro a
    obtain ⟨b, hb⟩ := h₁ (up e he a)
    exact ⟨down e he b, hb⟩
  · intro b
    obtain ⟨a, ha⟩ := h₂ (up e he b)
    exact ⟨down e he a, ha⟩

end SmoothAtlasTransfer

open SmoothAtlasTransfer

/-- Transport only the smoothness witnesses. The charts, curves,
transverse measures, homeomorphism and stretch factor stay unchanged. -/
theorem isPseudoAnosov_of_smooth_id {f : X ≃ₜ X}
    (e : SmoothSurfaceEquiv R.toRiemannSurface S.toRiemannSurface)
    (he : e.toHomeomorph = Homeomorph.refl X)
    (hpos : letI := R.toRiemannAtlas.toChartedSpace
            LiZhongQC.IsOrientationPreservingRS f)
    (h : IsPseudoAnosov S f) : IsPseudoAnosov R f := by
  obtain ⟨_, F, G, hF, hG, ht, l, hl, hf, hg⟩ := h
  exact ⟨hpos, foliation e he F, foliation e he G, nondegenerate e he hF,
    nondegenerate e he hG, transverse e he ht, l, hl, homothety e he hf, homothety e he hg⟩


end LowDimensionalTopology.Geometry.Teichmuller
