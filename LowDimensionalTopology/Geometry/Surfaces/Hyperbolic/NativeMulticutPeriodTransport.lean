module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeMulticutCoherentFrameTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalMulticutTransportedGaps

/-! A genuine covering homeomorphism gives the complete original ordered
period in the target metric with the same cuff labels and deck closure. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces.NativeMulticutCrossingPeriodData
open Hyperbolic
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

set_option backward.isDefEq.respectTransparency false in
theorem exists_transported_period_data
    {ι : Type*} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S)
    (q : ι → OriginalClosedGeodesic M) (r : ι → OriginalClosedGeodesic N)
    (hq : ∀ j, Function.Injective ((q j).periodic.lift : AddCircle (1 : ℝ) → X))
    (hr : ∀ j, Function.Injective ((r j).periodic.lift : AddCircle (1 : ℝ) → Y))
    (hdis : Pairwise (fun j k => Disjoint (range (q j).curve) (range (q k).curve)))
    {Γ Δ : Subgroup Deck} {reference : ι → Deck} {b : LiZhongQC.Loop X} {T : ℝ} {n : ℕ}
    (d : NativeMulticutCrossingPeriodData M.halfPlaneCover Γ
      (fun j => range (q j).curve) reference b T n) (hn : 0 < n)
    (href : ∀ j, M.halfPlaneCover '' range (fun u : ℝ => reference j • imaginaryAxisParam u) =
      range (q j).curve)
    (f : X ≃ₜ Y) (F : ℍ ≃ₜ ℍ)
    (hF : ∀ z, N.halfPlaneCover (F z) = f (M.halfPlaneCover z))
    (htrace : ∀ j, f '' range (q j).curve = range (r j).curve)
    (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (hp' : let := S.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Δ N.halfPlaneCover)
    (hD : realSLMobius d.deck ≠ 1) (htD : 4 < (Matrix.trace d.deck.val) ^ 2)
    (E : Deck) (hEΔ : E ∈ Δ) (hE : realSLMobius E ≠ 1) (htE : 4 < (Matrix.trace E.val) ^ 2)
    (hDE : ∀ z : ℍ, F (d.deck • z) = E • F z) :
    ∃ (targetReference : ι → Deck)
      (d' : NativeMulticutCrossingPeriodData N.halfPlaneCover Δ
        (fun j => range (r j).curve) targetReference
        ⟨f b.1, b.2.map f.continuous⟩ (hTranslationLength (hSLIsometry E)) n),
      d'.deck = E ∧ d'.label = d.label ∧
        (∀ j, F '' range (fun u : ℝ => reference j • imaginaryAxisParam u) =
          range (fun u : ℝ => targetReference j • imaginaryAxisParam u)) ∧
        ∀ i, F '' range (fun u : ℝ => d.normalizer i • imaginaryAxisParam u) =
          range (fun u : ℝ => d'.normalizer i • imaginaryAxisParam u) := by
  classical
  choose targetReference htargetReference using fun j =>
    (q j).exists_transported_full_axis_frame (r j) (hq j) (hr j) f F hF (htrace j)
      (reference j) (href j).subset
  obtain ⟨A, hA, hAmem, hAlast⟩ := d.exists_coherent_transported_frames M N hn f F hF hp hp'
    E hEΔ hDE targetReference htargetReference
  obtain ⟨δ, hδ, hδperiod, τ, hτzero, hτlast, hcross⟩ :=
    d.exists_ordered_conjugate_axis_crossings hn hD htD E hE htE F hDE A hA
  have hdisr : Pairwise (fun j k => Disjoint (range (r j).curve) (range (r k).curve)) := by
    intro j k hjk
    rw [← htrace j, ← htrace k]
    apply disjoint_left.mpr
    rintro z ⟨u, hu, rfl⟩ ⟨v, hv, hve⟩
    exact disjoint_left.mp (hdis hjk) hu (f.injective hve ▸ hv)
  let L (i : Fin (n + 1)) := (HalfPlaneLine.vertical 0).realGLMap
    (Matrix.SpecialLinearGroup.mapGL ℝ (A i))
  have hLrange (i : Fin (n + 1)) : range (fun u : ℝ => A i • imaginaryAxisParam u) =
      (L i).carrier := translated_imaginaryAxisParam_range _
  have hLtrace (i : Fin (n + 1)) : N.halfPlaneCover '' (L i).carrier =
      range (r (d.label i)).curve := by
    rw [← hLrange, ← hA i, image_image]
    change (N.halfPlaneCover ∘ F) '' _ = _
    rw [show N.halfPlaneCover ∘ F = f ∘ M.halfPlaneCover from funext hF,
      image_comp, d.trace i, htrace]
  have hLdis (i j : Fin (n + 1)) (hij : i ≠ j) : Disjoint (L i).carrier (L j).carrier := by
    rw [← hLrange, ← hLrange, ← hA i, ← hA j]
    apply disjoint_left.mpr
    rintro z ⟨u, hu, rfl⟩ ⟨v, hv, hve⟩
    exact disjoint_left.mp (d.normalizer_ranges_disjoint i j hij) hu (F.injective hve ▸ hv)
  have hpair : Pairwise (fun i j => (L i).HDisjoint (L j)) := by
    intro i j hij
    by_cases he : d.label i = d.label j
    · apply (r (d.label i)).complete_lift_lines_hDisjoint (hr _) (L i) (L j)
        (hLtrace i).subset (by rw [hLtrace, he])
      intro heL
      exact disjoint_left.mp (hLdis i j hij) (hLrange i ▸ hcross i)
        (congrArg HalfPlaneLine.carrier heL ▸ (hLrange i ▸ hcross i))
    · exact (r (d.label i)).complete_lift_lines_hDisjoint_of_disjoint_traces
        (r (d.label j)) (hr _) (hr _) (hdisr he) (L i) (L j)
        (hLtrace i).subset (hLtrace j).subset
  have hcov : LiZhongQC.Covers N.halfPlaneCover E ⟨f b.1, b.2.map f.continuous⟩ := by
    obtain ⟨κ, hκ, hproj, hend⟩ := d.covers
    refine ⟨fun u => F (κ u), F.continuous.comp_continuousOn hκ, ?_, ?_⟩
    · intro u hu
      rw [hF, hproj u hu]
      rfl
    · change F (κ 1) = E • F (κ 0)
      rw [hend, hDE]
  have hlower (z : ℍ) : hTranslationLength (hSLIsometry E) ≤ dist z (E • z) := by
    apply csInf_le (show BddBelow (range (hDisplacement (hSLIsometry E))) from
      ⟨0, by rintro _ ⟨w, rfl⟩; exact dist_nonneg⟩)
    exact ⟨z, rfl⟩
  let d' : NativeMulticutCrossingPeriodData N.halfPlaneCover Δ
      (fun j => range (r j).curve) targetReference
      ⟨f b.1, b.2.map f.continuous⟩ (hTranslationLength (hSLIsometry E)) n :=
    { deck := E
      deck_mem := hEΔ
      covers := hcov
      period_pos := hHyperbolic_translationLength_pos E hE htE
      displacement_lower := hlower
      clock := δ
      geodesic := hδ
      equivariance := hδperiod
      cuts := τ
      cuts_zero := hτzero
      cuts_last := hτlast
      label := d.label
      label_last := d.label_last
      normalizer := A
      normalizer_mem := hAmem
      normalizer_last := hAlast
      crossing := hcross
      trace := fun i => (hLrange i).symm ▸ hLtrace i
      gap := gap_of_ordered_transported_axis_crossings q r hq hr hdis hdisr d hn
        f F hF htrace A hA δ hδ τ hcross
      pairwise_disjoint := hpair }
  exact ⟨targetReference, d', rfl, rfl, htargetReference, hA⟩

end LowDimensionalTopology.Geometry.Surfaces.NativeMulticutCrossingPeriodData
