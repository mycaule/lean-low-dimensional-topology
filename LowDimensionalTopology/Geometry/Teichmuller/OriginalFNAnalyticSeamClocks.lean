/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNAnalyticAmbientOrientation
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNPantsClockChart

/-! The actual analytic boundary identification in the two chosen
positive charts produces the local circle and side laws at every anchor.
In particular it need not extend to one analytic map along the whole cuff. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    {M : HyperbolicSurfaceModel R} {N : HyperbolicSurfaceModel S}
    {U : Set X} {V : Set Y}
    {q : Fin 3 → OriginalClosedGeodesic M} {p : Fin 3 → OriginalClosedGeodesic N}
    {ht : ∀ i, range (q i).curve ⊆ closure U} {hu : ∀ i, range (p i).curve ⊆ closure V}

/-- Conjugating the actual cuff identification by the actual clocks
realizes its standard-circle map by positive analytic-seam comparisons. -/
theorem OriginalAnalyticSeamGerms.standard
    (P : OriginalPantsClockChart U q ht) (Q : OriginalPantsClockChart V p hu)
    (i k : Fin 3) (H : range (q i).curve ≃ₜ range (p k).curve)
    (hs : OriginalAnalyticSeamGerms R S U V _ _ H) :
    HasPositiveStandardSeamGerms i k
      ((P.ambientClock i).trans (H.trans (Q.ambientClock k).symm)) := by
  intro u
  let l := P.ambientClock i
  let r := Q.ambientClock k
  let h := l.trans (H.trans r.symm)
  obtain ⟨E, _hz, _hpoint, ha, hb, hside⟩ := hs (l u)
  let F := standardAmbientSeamChange P.chart Q.chart E
  have hb' : ∀ᶠ v in 𝓝 u, (l v).val ∈ E.source ∧ E (l v).val = (r (h v)).val := by
    filter_upwards [(l.continuous.tendsto u).eventually hb] with v hv
    change (l v).val ∈ E.source ∧ E (l v).val = (r (r.symm (H (l v)))).val
    rwa [r.apply_symm_apply]
  have hc := standardAmbientSeamChange_circle_germ P.chart Q.chart E
    (fun v => (l v).val) (fun v => (r v).val)
    (fun v => (pantsBoundaryClock i v).val) (fun v => (pantsBoundaryClock k v).val) h
    (fun v => (P.ambientClock_square i v).1) (fun v => (Q.ambientClock_square k v).1)
    (fun v => (P.ambientClock_square i v).2) (fun v => (Q.ambientClock_square k v).2) u hb'
  refine ⟨F, hc, ?_, standardAmbientSeamChange_localOrientation_complex R S P.chart Q.chart E
    ha P.positive Q.positive _⟩
  have hinv : P.chart.symm (pantsBoundaryClock i u).val = (l u).val := by
    rw [← (P.ambientClock_square i u).2, P.chart.left_inv (P.ambientClock_square i u).1]
  have hside' := standardAmbientSeamChange_sides P.chart Q.chart E U V
    pantsPlanarRegion pantsClosedPlanarRegion P.inside P.closed Q.inside Q.closed
    (pantsBoundaryClock i u).val hc.self_of_nhds.1 (by rw [hinv]; exact hside)
  exact hside'.mono fun _ hv => hv.2

/-- The analytic seam maps give positive standard germs simultaneously
for the actual paired clocks in all of the chosen closed cores. -/
theorem exists_original_paired_standard_clocks
    {g : ℕ} (inc : OriginalFNCuffIncidence g)
    {Y : Fin (2 * g - 2) → Type} [∀ a, TopologicalSpace (Y a)]
    (R : ∀ a, RiemannSurface (Y a)) (M : ∀ a, HyperbolicSurfaceModel (R a))
    (U : ∀ a, Set (Y a)) (q : ∀ a, Fin 3 → OriginalClosedGeodesic (M a))
    (ht : ∀ a i, range (q a i).curve ⊆ closure (U a))
    (H : ∀ j : Fin (3 * g - 3),
      range (q (inc.copy (j, 0)).1 (inc.copy (j, 0)).2).curve ≃ₜ
        range (q (inc.copy (j, 1)).1 (inc.copy (j, 1)).2).curve)
    (hp : ∀ a, OriginalPositivePantsComparison (R a) (U a) (fun i => range (q a i).curve))
    (hH : ∀ j, OriginalAnalyticSeamGerms (R (inc.copy (j, 0)).1) (R (inc.copy (j, 1)).1)
      (U (inc.copy (j, 0)).1) (U (inc.copy (j, 1)).1) _ _ (H j)) :
    ∃ (C : ∀ a, closure (U a) ≃ₜ pantsClosedPlanarRegion)
      (κ : ∀ s : Fin (3 * g - 3) × Fin 2,
        Circle ≃ₜ range (originalPantsCuffParameter (U (inc.copy s).1)
          (q (inc.copy s).1 (inc.copy s).2) (ht _ _))),
      (∀ s v, C (inc.copy s).1 (κ s v).val = pantsBoundaryClock (inc.copy s).2 v) ∧
      ∀ j, HasPositiveStandardSeamGerms (inc.copy (j, 0)).2 (inc.copy (j, 1)).2
        ((κ (j, 0)).trans ((originalPantsCoreBoundaryMap inc R M U q ht H j).trans
          (κ (j, 1)).symm)) := by
  let P (a : Fin (2 * g - 2)) := Classical.choice ((hp a).clockChart (ht a))
  let κ := fun s => (P (inc.copy s).1).clock (inc.copy s).2
  refine ⟨fun a => (P a).core, κ, fun s => (P (inc.copy s).1).square (inc.copy s).2, ?_⟩
  intro j
  unfold originalPantsCoreBoundaryMap
  rw [paired_clock_change_carrier]
  exact OriginalAnalyticSeamGerms.standard (P (inc.copy (j, 0)).1) (P (inc.copy (j, 1)).1)
    (inc.copy (j, 0)).2 (inc.copy (j, 1)).2 (H j) (hH j)

end LowDimensionalTopology.Geometry.Teichmuller
