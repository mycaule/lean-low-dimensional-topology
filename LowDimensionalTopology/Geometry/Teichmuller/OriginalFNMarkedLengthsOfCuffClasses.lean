/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedRealizationExistence
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNOrientedTraceMarking
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNCuffPreservingReflection
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedLengthSpectrum

/-! A cuff-compatible marking supplies the unchanged original incidence,
complete realization and marked transport. Uniqueness of full geodesic
length in a free class retains every prescribed length. No target
realization, target incidence or transport is an input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic LiZhongQC

/-- Actual oriented cuff classes suffice to recover the entire original
realization with its original incidence and full transport, preserving
both the geometric trace and complete length of each supplied geodesic. -/
theorem OriginalFNRealization.exists_marked_realization_of_cuff_classes
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {M : HyperbolicSurfaceModel R.toRiemannSurface}
    {inc : OriginalFNCuffIncidence g} (D₀ : OriginalFNRealization M inc)
    (hg : 1 < g) (hR : R.HasGenus g) (m : MarkedRiemannSurface.{0, 0} R)
    (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
    (c : Fin (3 * g - 3) → OriginalClosedGeodesic N)
    (hfree : ∀ j, FreelyHomotopic
      ⟨m.markingMap (D₀.cuff j).toLoop.1, (D₀.cuff j).toLoop.2.map m.markingMap.continuous⟩
      (c j).toLoop) :
    ∃ (D : OriginalFNRealization N inc) (_t : OriginalFNMarkedTransport D₀ m D),
      ∀ j, range (D.cuff j).curve = range (c j).curve ∧ (D.cuff j).length = (c j).length := by
  let := m.surface.compactSpace
  obtain ⟨⟨D, t⟩⟩ := D₀.exists_marked_realization hg hR m N
  refine ⟨D, t, fun j => ?_⟩
  have hh := s30b_fh_trans (s30b_fh_symm (t.cuff_orientation j)) (hfree j)
  have he := (D.cuff j).lengthTrace_eq_of_freelyHomotopic (c j) hh
  exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

/-- An actual cuff-trace homeomorphism and a negative cuff-preserving
reference map yield a genuine positive marked target with the original
incidence, full original transport and every supplied complete cuff
length. Their existence is still an explicit hypothesis. -/
theorem OriginalFNRealization.exists_marked_lengths_of_trace_homeomorph
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (S : ClosedRiemannSurface Y)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc) (N : HyperbolicSurfaceModel S.toRiemannSurface)
    (c : Fin (3 * g - 3) → OriginalClosedGeodesic N)
    (hc : ∀ j, Function.Injective ((c j).periodic.lift : AddCircle (1 : ℝ) → Y))
    (f : X ≃ₜ Y) (himage : ∀ j, f '' range (D₀.cuff j).curve = range (c j).curve)
    (J : X ≃ₜ X) (hJcuff : ∀ j, J '' range (D₀.cuff j).curve = range (D₀.cuff j).curve)
    (hJ : let := R.t2Space
      let := R.toRiemannAtlas.toChartedSpace
      R.toRiemannSurface.complexHomologicalOrientation.comap J.isOpenEmbedding ≠
        R.toRiemannSurface.complexHomologicalOrientation) :
    ∃ (m : MarkedRiemannSurface.{0, 0} R)
      (N' : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N' inc) (_t : OriginalFNMarkedTransport D₀ m D),
      ∀ j, (D.cuff j).length = (c j).length := by
  obtain ⟨F, hF, c', _, _, hlength, _, hfree⟩ :=
    D₀.exists_positive_smooth_marked_trace_family R S hg hR N c hc f himage J hJcuff hJ
  let m : MarkedRiemannSurface.{0, 0} R :=
    { carrier := Y
      topology := inferInstance
      surface := S
      marking := F
      orientation_preserving := hF }
  obtain ⟨D, t, hD⟩ := D₀.exists_marked_realization_of_cuff_classes hg hR m N c' hfree
  exact ⟨m, N, D, t, fun j => (hD j).2.trans (hlength j)⟩

/-- An actual homeomorphism carrying every original cuff trace onto its
specified target trace suffices for a complete positive marked realization.
The cuff-preserving negative reference map is now constructed internally;
no orientation, reflection or target incidence witness is supplied. -/
theorem OriginalFNRealization.exists_marked_lengths_of_cuff_trace_homeomorph
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (S : ClosedRiemannSurface Y)
    {g : ℕ} (hg : 1 < g) (hR : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc) (N : HyperbolicSurfaceModel S.toRiemannSurface)
    (c : Fin (3 * g - 3) → OriginalClosedGeodesic N)
    (hc : ∀ j, Function.Injective ((c j).periodic.lift : AddCircle (1 : ℝ) → Y))
    (f : X ≃ₜ Y) (himage : ∀ j, f '' range (D₀.cuff j).curve = range (c j).curve) :
    ∃ (m : MarkedRiemannSurface.{0, 0} R)
      (N' : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N' inc) (_t : OriginalFNMarkedTransport D₀ m D),
      ∀ j, (D.cuff j).length = (c j).length := by
  obtain ⟨J, hJcuff, hJ⟩ := D₀.exists_cuff_preserving_negative_homeomorph R hg hR
  exact D₀.exists_marked_lengths_of_trace_homeomorph R S hg hR N c hc f himage J hJcuff hJ

end LowDimensionalTopology.Geometry.Teichmuller
