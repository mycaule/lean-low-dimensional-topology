/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredArcCoordinates

/-! Local plaque coordinates and comparison with a reference transverse arc by holonomy. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.Measured
open Surfaces Filter
open scoped ENNReal NNReal

open Metric

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {F : SingularMeasuredFoliation R}


/-- Locally on the indicated set the fibers are exactly the actual plaques.
The index space can also be a closed parameter interval. -/
def PlaqueKey {T : Type*} (F : SingularMeasuredFoliation R) (r : X → T) (U : Set X) : Prop :=
  ∀ x ∈ U, ∃ e ∈ F.atlas.charts, ∃ V ∈ 𝓝[U] x, V ⊆ e.source ∧
    ∀ y ∈ V, ∀ z ∈ V, (e y).im = (e z).im ↔ r y = r z

/-- A real coordinate gives the true transverse mass of every embedded
monotone arc in this patch. -/
def Calibrated (F : SingularMeasuredFoliation R) (u : X → ℝ) (U : Set X) : Prop :=
  PlaqueKey F u U ∧
    ∀ a : F.atlas.TransverseArc, (∀ t, a.curve t ∈ U) →
      Function.Injective (u ∘ a.curve) → mass F a = |u (a.curve 1) - u (a.curve 0)|

variable {T T' : Type*} {r : X → T} {U W : Set X}

theorem PlaqueKey.restrict (h : PlaqueKey F r U) (hW : W ⊆ U) :
    PlaqueKey F r W := by
  intro x hx
  obtain ⟨e, he, V, hv, hs, hp⟩ := h x (hW hx)
  exact ⟨e, he, V, nhdsWithin_mono _ hW hv, hs, hp⟩

theorem PlaqueKey.congr {s : X → T'} (h : PlaqueKey F r U)
    (hs : ∀ x ∈ U, ∀ y ∈ U, r x = r y ↔ s x = s y) :
    PlaqueKey F s U := by
  intro x hx
  obtain ⟨e, he, V, hv, hsub, hp⟩ := h x hx
  exact ⟨e, he, V ∩ U, inter_mem hv self_mem_nhdsWithin, inter_subset_left.trans hsub,
    fun y hy z hz => (hp y hy.1 z hz.1).trans (hs y hy.2 z hz.2)⟩

theorem PlaqueKey.exists_arc (h : PlaqueKey F r U)
    (c : unitInterval → X) (hc : Continuous c) (hm : ∀ t, c t ∈ U)
    (hi : Function.Injective (r ∘ c)) :
    ∃ a : F.atlas.TransverseArc, ∀ t, a.curve t = c t := by
  let := R.t2Space
  refine ⟨⟨⟨c, hc⟩, hc.isClosedEmbedding hi.of_comp |>.isEmbedding, ?_, ?_⟩, fun _ => rfl⟩
  · intro t
    obtain ⟨e, he, V, hv, hs, _⟩ := h _ (hm t)
    exact F.atlas.chart_regular e he (hs (mem_of_mem_nhdsWithin (hm t) hv))
  intro t
  obtain ⟨e, he, V, hv, hs, hp⟩ := h _ (hm t)
  have hn : c ⁻¹' V ∈ 𝓝 t := (tendsto_nhdsWithin_iff.mpr
    ⟨hc.tendsto t, Eventually.of_forall hm⟩) hv
  obtain ⟨a, b, ht, hab, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hn
  have hc' : ContinuousOn (fun u => (e (c u)).im) (Icc a b) :=
    Complex.continuous_im.comp_continuousOn
      (e.continuousOn.comp hc.continuousOn fun _ hu => hs (hsub hu))
  have hi' : InjOn (fun u => (e (c u)).im) (Icc a b) := fun _ hu _ hv' huv =>
    hi ((hp _ (hsub hu) _ (hsub hv')).mp huv)
  have hm' := hc'.strictMonoOn_of_injOn_Icc' (ht.1.trans ht.2) hi'
  exact ⟨e, he, interior (Icc a b), isOpen_interior, mem_interior_iff_mem_nhds.mpr hab,
    fun _ hu => hs (hsub (interior_subset hu)),
    hm'.imp (fun h' => h'.mono interior_subset) (fun h' => h'.mono interior_subset)⟩

theorem PlaqueKey.mass_homotopy (h : PlaqueKey F r U)
    (a b : F.atlas.TransverseArc) (H : ContinuousMap.Homotopy a.curve b.curve)
    (hU : ∀ s t, H (s, t) ∈ U) (hr : ∀ s t, r (H (s, t)) = r (a.curve t))
    (ha : Function.Injective (r ∘ a.curve)) : mass F a = mass F b := by
  have hH : F.atlas.IsLeafwiseTransverseIsotopy a b H := by
    constructor
    · intro s
      refine h.exists_arc (fun t => H (s, t)) (by fun_prop) (hU s) ?_
      exact fun _ _ h' => ha ((hr s _).symm.trans (h'.trans (hr s _)))
    · intro s t
      obtain ⟨e, he, V, hv, hs, hp⟩ := h _ (hU s t)
      have hn : {u | H (u, t) ∈ V} ∈ 𝓝 s :=
        (tendsto_nhdsWithin_iff.mpr ⟨(show Continuous (fun u => H (u, t)) by fun_prop).tendsto s,
          Eventually.of_forall (fun u => hU u t)⟩) hv
      obtain ⟨J, hJ, ho, hmem⟩ := _root_.mem_nhds_iff.mp hn
      exact ⟨e, he, J, ho, hmem, fun u hu => ⟨hs (hJ hu),
        (hp _ (hJ hu) _ (hJ hmem)).mpr ((hr u t).trans (hr s t).symm)⟩⟩
  exact congrArg (fun μ : Measure unitInterval => μ.real univ) (F.transverse.holonomy a b H hH)


/-- Sliding along actual plaques to a fixed transversal determines the
mass of every transverse chord. The given reference may extend beyond
the region swept out by the slides. -/
theorem calibrated_of_projection (hF : F.IsNondegenerate)
    (a : F.atlas.TransverseArc) (u : X → unitInterval) (H : unitInterval → X → X)
    (hW : W ⊆ U) (hr : PlaqueKey F r U) (hu : ContinuousOn u W)
    (he : ∀ x ∈ W, ∀ y ∈ W, r x = r y ↔ u x = u y)
    (hH : ContinuousOn (Function.uncurry H) (univ ×ˢ W))
    (h₀ : ∀ x ∈ W, H 0 x = x)
    (h₁ : ∀ x ∈ W, H 1 x = a.curve (u x))
    (hs : ∀ t, ∀ x ∈ W, H t x ∈ U ∧ r (H t x) = r x) :
    Calibrated F (coordinate F a ∘ u) W := by
  refine ⟨((hr.restrict hW).congr he).congr
    (fun _ _ _ _ => (strictMono_coordinate hF a).injective.eq_iff.symm), ?_⟩
  intro b hb hi
  have hib : Function.Injective (r ∘ b.curve) :=
    fun x y h => hi (congrArg (coordinate F a) ((he _ (hb x) _ (hb y)).mp h))
  have hc : Continuous (u ∘ b.curve) := hu.comp_continuous b.curve.continuous hb
  obtain ⟨d, hd⟩ := hr.exists_arc (H 1 ∘ b.curve)
    (hH.comp_continuous (f := fun x => (1, b.curve x)) (by fun_prop)
      (fun x => ⟨mem_univ _, hb x⟩))
    (fun x => (hs 1 _ (hb x)).1) (by
      intro x y h
      exact hib ((hs 1 _ (hb x)).2.symm.trans (h.trans (hs 1 _ (hb y)).2)))
  let G : ContinuousMap.Homotopy b.curve d.curve :=
    { toFun := fun p => H p.1 (b.curve p.2)
      continuous_toFun := hH.comp_continuous
        (f := fun p : unitInterval × unitInterval => (p.1, b.curve p.2))
        (by fun_prop) (fun p => ⟨mem_univ _, hb p.2⟩)
      map_zero_left := fun x => h₀ _ (hb x)
      map_one_left := fun x => (hd x).symm }
  rw [hr.mass_homotopy b d G (fun s t => (hs s _ (hb t)).1)
    (fun s t => (hs s _ (hb t)).2) hib]
  exact mass_of_parameter hF a d _ hc (fun _ _ hp => hi (congrArg (coordinate F a) hp))
    (fun t => (hd t).trans (h₁ _ (hb t)))

theorem Calibrated.restrict {u : X → ℝ} (h : Calibrated F u U) (hW : W ⊆ U) :
    Calibrated F u W :=
  ⟨h.1.restrict hW, fun a ha => h.2 a (fun t => hW (ha t))⟩

theorem Calibrated.congr {u v : X → ℝ} (h : Calibrated F u U)
    (he : ∀ x ∈ U, ∀ y ∈ U, |u y - u x| = |v y - v x|) : Calibrated F v U := by
  have hk (x) (hx : x ∈ U) (y) (hy : y ∈ U) : u x = u y ↔ v x = v y := by
    rw [← sub_eq_zero, ← abs_eq_zero, he y hy x hx, abs_eq_zero, sub_eq_zero]
  refine ⟨h.1.congr hk, ?_⟩
  intro a ha hi
  rw [← he _ (ha 0) _ (ha 1)]
  exact h.2 a ha (fun x y hxy => hi ((hk _ (ha x) _ (ha y)).mp hxy))


end LowDimensionalTopology.Geometry.Teichmuller.Measured
