module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeMulticutPeriodTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeMulticutPeriodLength
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.NativeMulticutClockMinimum
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsHomeomorphicTargetTransport

/-! Full multicuff periods in arbitrary actual homeomorphic closed targets.
The true target hyperbolic deck element and all lift-line images are produced. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ

theorem HyperbolicSurfaceModel.exists_homeomorphic_halfPlane_lift
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : RiemannSurface X} {S : RiemannSurface Y}
    (M : HyperbolicSurfaceModel R) (N : HyperbolicSurfaceModel S) (f : X ≃ₜ Y) :
    ∃ F : ℍ ≃ₜ ℍ, ∀ z, N.halfPlaneCover (F z) = f (M.halfPlaneCover z) := by
  obtain ⟨G, hG⟩ := M.exists_homeomorphic_disc_lift N f (originalSLDiscCoordinate UpperHalfPlane.I)
  let F := originalSLDiscCoordinate.trans (G.trans originalSLDiscCoordinate.symm)
  refine ⟨F, fun z => ?_⟩
  change N.discCover (originalSLDiscCoordinate
      (originalSLDiscCoordinate.symm (G (originalSLDiscCoordinate z)))) =
    f (M.discCover (originalSLDiscCoordinate z))
  rw [originalSLDiscCoordinate.apply_symm_apply, hG]

namespace NativeMulticutCrossingPeriodData

set_option backward.isDefEq.respectTransparency false in
theorem exists_closedSurface_transported_period_data
    {ι : Type*} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ClosedRiemannSurface X) (S : ClosedRiemannSurface Y)
    (M : HyperbolicSurfaceModel R.toRiemannSurface) (N : HyperbolicSurfaceModel S.toRiemannSurface)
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
    (hp' : let := S.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Δ N.halfPlaneCover) :
    ∃ (E : Deck) (targetReference : ι → Deck)
      (d' : NativeMulticutCrossingPeriodData N.halfPlaneCover Δ
        (fun j => range (r j).curve) targetReference
        ⟨f b.1, b.2.map f.continuous⟩ (hTranslationLength (hSLIsometry E)) n),
      E ∈ Δ ∧ realSLMobius E ≠ 1 ∧ 4 < (Matrix.trace E.val) ^ 2 ∧
        (∀ z : ℍ, F (d.deck • z) = E • F z) ∧ d'.deck = E ∧ d'.label = d.label ∧
        (∀ j, F '' range (fun u : ℝ => reference j • imaginaryAxisParam u) =
          range (fun u : ℝ => targetReference j • imaginaryAxisParam u)) ∧
        ∀ i, F '' range (fun u : ℝ => d.normalizer i • imaginaryAxisParam u) =
          range (fun u : ℝ => d'.normalizer i • imaginaryAxisParam u) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := S.toRiemannAtlas.toChartedSpace
  let := S.compactSpace
  obtain ⟨hD, htD, _hlen⟩ := d.source_hyperbolic_and_length R hp
  obtain ⟨E, hEΔ, hDE⟩ := M.exists_realSL_conjugate_of_actual_cover_lift N f F hF hp hp' d.deck d.deck_mem
  have hnoncentral : E ≠ 1 ∧ E ≠ -1 := by
    constructor <;> intro he
    all_goals
      have h := hDE (d.clock 0)
      rw [he] at h
      simp only [one_smul, LiZhongQC.s27g_neg_one_smul] at h
      have hperiod := d.equivariance 0
      rw [zero_add] at hperiod
      have hc : d.clock T = d.clock 0 := hperiod.trans (F.injective h)
      exact (ne_of_gt d.period_pos) (d.geodesic.1.injective hc)
  have hhyper : LiZhongQC.IsHyperbolic E :=
    LiZhongQC.s27f_hyp hp' hEΔ hnoncentral.1 hnoncentral.2
  have htE : 4 < (Matrix.trace E.val) ^ 2 := by
    have h : 2 < |Matrix.trace E.val| := by
      simpa only [LiZhongQC.IsHyperbolic, LiZhongQC.slTrace, Matrix.trace_fin_two] using hhyper
    nlinarith [sq_abs (Matrix.trace E.val)]
  have hE : realSLMobius E ≠ 1 := by
    intro h
    have he := hSL_trace_sq_of_projection_one E h
    linarith
  obtain ⟨targetReference, d', hd', hlabel, href', hframes⟩ :=
    d.exists_transported_period_data M N q r hq hr hdis hn href f F hF htrace hp hp'
      hD htD E hEΔ hE htE hDE
  exact ⟨E, targetReference, d', hEΔ, hE, htE, hDE, hd', hlabel, href', hframes⟩

end NativeMulticutCrossingPeriodData
end LowDimensionalTopology.Geometry.Surfaces
