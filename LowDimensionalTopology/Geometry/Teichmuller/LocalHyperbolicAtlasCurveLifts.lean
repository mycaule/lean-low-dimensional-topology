/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Geodesic.LocalTrace
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalClosedGeodesicTraceUniqueness

/-! True local SL relations between the same native cover and raw
hyperbolic charts transfer local line traces to every actual continuous
cover lift. Connected propagation then gives one complete supporting
line, while retaining arbitrary original curve clocks. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

universe u v
variable {Y : Type u} [TopologicalSpace Y] {S : RiemannSurface Y}
variable (N : HyperbolicSurfaceModel S) {ι : Type v} (T : ι → OpenPartialHomeomorph Y ℍ)
variable (hSL : ∀ i z, N.halfPlaneCover z ∈ (T i).source →
  ∃ A : Deck, (fun w => T i (N.halfPlaneCover w)) =ᶠ[𝓝 z] fun w => A • w)

include hSL in
/-- Every actual continuous lift of a curve locally straight in the raw
charts has genuine local line germs in the same native half-plane cover. -/
theorem local_hLine_germs_of_hyperbolic_chart_germs
    (α : ℝ → Y) (f : C(ℝ, ℍ)) (hproj : ∀ t, N.halfPlaneCover (f t) = α t)
    (hstraight : ∀ t, ∃ (i : ι) (L : Set ℍ), α t ∈ (T i).source ∧
      IsHalfPlaneHLine L ∧ ∀ᶠ s in 𝓝 t, T i (α s) ∈ L) :
    ∀ t, ∃ L : Set ℍ, IsHalfPlaneHLine L ∧ ∀ᶠ s in 𝓝 t, f s ∈ L := by
  intro t
  obtain ⟨i, L, hti, hL, hnear⟩ := hstraight t
  obtain ⟨A, hA⟩ := hSL i (f t) (by rwa [hproj])
  obtain ⟨K, hK⟩ := exists_halfPlaneLine_of_isHLine hL
  obtain ⟨J, hJ⟩ := LowDimensionalTopology.Geometry.Hyperbolic.Isometry.halfPlane_image_hLine
    (show Isometry (fun z : ℍ => A⁻¹ • z) from isometry_smul ℍ A⁻¹) K
  refine ⟨J.carrier, J.isHLine, ?_⟩
  have hcomp := f.continuous.continuousAt.eventually hA
  filter_upwards [hnear, hcomp] with s hs hAs
  have hvalue : T i (α s) = A • f s := by simpa only [hproj] using hAs
  rw [← hJ]
  refine ⟨T i (α s), hK.symm ▸ hs, ?_⟩
  rw [hvalue]
  exact inv_smul_smul A (f s)

include hSL in
/-- The native lift and its complete supporting line are produced from
the actual curve, raw chart germs, and local arc injectivity. -/
theorem exists_native_hLine_lift_of_hyperbolic_chart_germs
    (α : ℝ → Y) (hα : Continuous α) (hinj : IsLocallyInjective α)
    (hstraight : ∀ t, ∃ (i : ι) (L : Set ℍ), α t ∈ (T i).source ∧
      IsHalfPlaneHLine L ∧ ∀ᶠ s in 𝓝 t, T i (α s) ∈ L) :
    ∃ (f : C(ℝ, ℍ)) (L : Set ℍ),
      (∀ t, N.halfPlaneCover (f t) = α t) ∧ IsHalfPlaneHLine L ∧ range f ⊆ L := by
  obtain ⟨z, hz⟩ := N.halfPlaneCover_surjective (α 0)
  obtain ⟨f, ⟨_hf₀, hpf⟩, _hfu⟩ :=
    N.halfPlaneCover_covering.existsUnique_continuousMap_lifts ⟨α, hα⟩ 0 z hz
  have hproj (t : ℝ) : N.halfPlaneCover (f t) = α t := congrFun hpf t
  have hfi : IsLocallyInjective (f : ℝ → ℍ) := by
    intro t
    obtain ⟨U, hU, htU, hUi⟩ := hinj t
    refine ⟨U, hU, htU, ?_⟩
    intro r hr s hs hrs
    exact hUi hr hs ((hproj r).symm.trans ((congrArg N.halfPlaneCover hrs).trans (hproj s)))
  obtain ⟨L, hL, hfL⟩ := exists_hLine_containing_range_of_locally_geodesic_arcs hfi
    (local_hLine_germs_of_hyperbolic_chart_germs N T hSL α f hproj hstraight)
  exact ⟨f, L, hproj, hL, hfL⟩

include hSL in
/-- In particular the same original source geodesic, moved by a genuine
homeomorphism, has the actual native line lift once its raw chart germs
are straight. Source clock, direction and full periodic traversal remain literal. -/
theorem OriginalClosedGeodesic.exists_native_hLine_lift_of_hyperbolic_chart_germs
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M) (E : X ≃ₜ Y)
    (hstraight : ∀ t, ∃ (i : ι) (L : Set ℍ), E (q.curve t) ∈ (T i).source ∧
      IsHalfPlaneHLine L ∧ ∀ᶠ s in 𝓝 t, T i (E (q.curve s)) ∈ L) :
    ∃ (f : C(ℝ, ℍ)) (L : Set ℍ),
      (∀ t, N.halfPlaneCover (f t) = E (q.curve t)) ∧ IsHalfPlaneHLine L ∧ range f ⊆ L := by
  have hi : IsLocallyInjective (fun t => E (q.curve t)) := by
    intro t
    obtain ⟨_U, a, b, _hU, _htU, hat, htb, _htrace, hinj, _hmin⟩ := q.locallyMinimizing.choose_spec t
    refine ⟨Ioo a b, isOpen_Ioo, ⟨hat, htb⟩, ?_⟩
    intro r hr s hs he
    exact hinj hr hs (E.injective he)
  exact LowDimensionalTopology.Geometry.Teichmuller.exists_native_hLine_lift_of_hyperbolic_chart_germs
    N T hSL
    (fun t => E (q.curve t)) (E.continuous.comp q.continuous) hi hstraight

end LowDimensionalTopology.Geometry.Teichmuller
