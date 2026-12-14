/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalModuliRegularLocus

/-! Exact original analytic zero-locus charts on the open dense locus. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped UpperHalfPlane Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC Filter
open scoped ENNReal NNReal

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
variable {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ)}
variable (hΓ : LiZhongQC.IsFuchsian Γ) {p : UpperHalfPlane → X}
variable (hp : letI := R.toRiemannAtlas.toChartedSpace;
  LiZhongQC.IsUniformization Γ p)

local notation "E" => Fin (3 * g - 3) → ℂ
local notation "Q" => CompactGenusModuliSpace g
local notation "hfree" =>
  @LiZhongQC.s27g_actsFreely X inferInstance R.toRiemannAtlas.toChartedSpace Γ p hp
local notation "Bers" => TeichmullerSpace.bersCoordinates R hg hgenus
  (canonicalHandleGroupPresentation g) hΓ hfree hp


open TeichmullerSpace
local notation "G" => gammaBersCoordinates R hg hgenus hΓ hfree hp
local notation "D" => Set.range Bers

local notation "π" => originalModuliAmbientProjection R hg hgenus hΓ hp



private def quotientHomeomorph {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B) (h : IsOpenQuotientMap f) (hi : Function.Injective f) : A ≃ₜ B :=
  let e := Equiv.ofBijective f ⟨hi, h.surjective⟩
  { e with
    continuous_toFun := h.continuous
    continuous_invFun := h.isQuotientMap.continuous_iff.mpr (by
      change Continuous (e.symm ∘ f)
      rw [show e.symm ∘ f = id from funext e.symm_apply_apply]
      exact continuous_id) }

theorem originalModuli_regular_has_chart {m : Q}
    (hm : m ∈ originalModuliRegularLocus R hg hgenus hΓ hp) :
    HasOriginalModuliFiniteAnalyticChart R hg hgenus hΓ hp m := by
  classical
  let : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
  obtain ⟨T, hs, ho, hi, z, hz, rfl⟩ := hm
  obtain ⟨hU, hq⟩ := QuotientGerm.open_image_quotient ho
    (fun x hx => map_nhds_originalModuliAmbientProjection R hg hgenus hΓ hp x (hs hx))
  let U := π '' T
  let P : T ≃ₜ U := quotientHomeomorph _ hq
    (fun x y he => Subtype.ext (hi x.property y.property (congrArg Subtype.val he)))
  let V := (Homeomorph.addRight z) ⁻¹' T
  have hV := ho.preimage (Homeomorph.addRight z).continuous
  have h0 : (0 : E) ∈ V := by
    change 0 + z ∈ T
    simpa only [zero_add] using hz
  let shift : V ≃ₜ T := (Homeomorph.addRight z).subtype (fun _ => Iff.rfl)
  let q := shift.trans P
  let K : Subgroup (E ≃L[ℂ] E) := ⊥
  let F : E → Fin 1 → ℂ := 0
  let e : U ≃ₜ {w : E | w ∈ T ∧ F w = 0} :=
    P.symm.trans ((Homeomorph.refl _).subtype (fun x => ⟨fun hx => ⟨hx, rfl⟩, fun h => h.1⟩))
  have he (x : E) (hx : x ∈ T) :
      (e ⟨π x, mem_image_of_mem _ hx⟩).val = x :=
    congrArg Subtype.val (P.symm_apply_apply ⟨x, hx⟩)
  have hk (k : K) : (k : E ≃L[ℂ] E) = 1 := Subgroup.mem_bot.mp k.property
  refine ⟨U, hU, mem_image_of_mem _ hz, V, hV, h0, K, q, 3*g-3, 1, T, F,
    fun x => x + z, e, ?_, ?_, q.isQuotientMap, ?_, ?_, ho, fun _ _ => analyticAt_const,
    fun _ _ => analyticAt_id.add analyticAt_const, ?_, ?_⟩
  · exact Set.finite_singleton 1
  · intro k
    rw [hk]
    exact mapsTo_id _
  · exact Subtype.ext (congrArg π (zero_add z))
  · intro v w
    constructor
    · intro h
      obtain rfl := q.injective h
      exact ⟨1, rfl⟩
    · rintro ⟨k, hk'⟩
      rw [hk] at hk'
      exact congrArg q (Subtype.ext hk')
  · intro v
    exact (he (v.val + z) v.property).symm
  intro S hS hSU f
  let b := fun x : Q => if h : x ∈ S then f ⟨x, h⟩ else 0
  let B := T ∩ π ⁻¹' S
  have hB : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    exact inter_mem (ho.mem_nhds hw.1)
      ((continuousAt_originalModuliAmbientProjection R hg hgenus hΓ hp _ (hs hw.1)).preimage_mem_nhds
        (hS.mem_nhds hw.2))
  change (∀ w ∈ D, π w ∈ S → AnalyticAt ℂ (b ∘ π) w) ↔ _
  constructor
  · intro h
    rintro ⟨x, hx⟩
    obtain ⟨u, hu, rfl⟩ := hSU hx
    refine ⟨B, b ∘ π, hB, inter_subset_left, ?_, fun w hw => h w (hs hw.1) hw.2, ?_⟩
    · change (e ⟨π u, _⟩).val ∈ B
      rw [he u hu]
      exact ⟨hu, hx⟩
    rintro ⟨y, hy⟩ _
    obtain ⟨w, hw, rfl⟩ := hSU hy
    change b (π (e ⟨π w, _⟩).val) = _
    rw [he w hw]
    exact dite_eq_left hy
  intro h w hw hws
  obtain ⟨v, hv, hve⟩ := hSU hws
  apply analyticAt_originalModuliPullback_of_sameFiber R hg hgenus hΓ hp b (hs hv) hw hve
  have hvs : π v ∈ S := hve.symm ▸ hws
  obtain ⟨A, H, hA, _, hmem, hH, hh⟩ := h ⟨π v, hvs⟩
  have hvm : v ∈ A := (he v hv) ▸ hmem
  apply (hH v hvm).congr
  filter_upwards [hA.mem_nhds hvm, hB.mem_nhds (show v ∈ B from ⟨hv, hvs⟩)] with y hy hy'
  have hys : π y ∈ S := hy'.2
  have hyh := hh ⟨π y, hys⟩
  change (e ⟨π y, _⟩).val ∈ A → H (e ⟨π y, _⟩).val = _ at hyh
  rw [he y hy'.1] at hyh
  simpa only [Function.comp_apply, b, dite_eq_left hys] using hyh hy

/-- All the original finite-chart clauses, including the local functions
on the analytic zero set, hold on a dense open part of the original quotient. -/
theorem originalModuli_analytic_chart_dense_open :
    letI : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
    ∃ O : Set Q, IsOpen O ∧ Dense O ∧
      ∀ m ∈ O, HasOriginalModuliFiniteAnalyticChart R hg hgenus hΓ hp m := by
  let : TopologicalSpace Q := CompactGenusModuliSpace.qcTopology R hg hgenus
  exact ⟨_, isOpen_originalModuliRegularLocus R hg hgenus hΓ hp,
    dense_originalModuliRegularLocus R hg hgenus hΓ hp,
    fun _ hm => originalModuli_regular_has_chart R hg hgenus hΓ hp hm⟩

end LowDimensionalTopology.Geometry.Teichmuller
