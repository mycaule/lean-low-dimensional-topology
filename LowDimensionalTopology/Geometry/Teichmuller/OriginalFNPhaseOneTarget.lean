/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularRawNativeRealization
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularNativePhaseLaw
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalSignedAngularQCRealization
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNMarkedTransportComposition

/-! Actual marked targets with all original ordered cuff phases equal to
one. Raw angular deformations set one literal circle phase at a time; the
finite iteration retains the entire original marked pants transport.
No normalized coordinate model, real branch or reflection is assumed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic Fuchsian

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
  {inc : OriginalFNCuffIncidence g}

/-- The literal identity marking retains every original closed intrinsic
copy and every complete cuff orientation. -/
def OriginalFNMarkedTransport.refl (D : OriginalFNRealization M inc) :
    OriginalFNMarkedTransport D (MarkedRiemannSurface.refl R) D where
  map := Homeomorph.refl X
  marking_homotopy := ContinuousMap.Homotopic.refl _
  cuff_orientation := by
    intro j
    refine ⟨⟨fun st => (D.cuff j).toLoop.2 st.2,
      (D.cuff j).toLoop.2.continuous.comp continuous_snd⟩, fun _ => rfl, fun _ => rfl, ?_⟩
    intro _s
    exact (D.cuff j).toLoop.2.source.trans (D.cuff j).toLoop.2.target.symm
  component_image := fun _a => image_id' _
  closureMap := fun _a => Homeomorph.refl _
  closure_projection := fun _a _z => rfl
  closure_cuff := fun _a _i => image_id' _

namespace AngularTwist

set_option backward.isDefEq.respectTransparency false in
/-- Set one prescribed original circle phase by an actual raw angular
deformation. All other phases, all full cuff lengths, and the full ordered
marked pants transport are retained. -/
theorem OriginalFNRealization.exists_marked_target_with_one_cuff_phase
    (R : ClosedRiemannSurface X) (hg : 1 < g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (D : OriginalFNRealization M inc) (j : Fin (3 * g - 3)) (phase : Circle) :
    ∃ (n : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel n.surface.toRiemannSurface)
      (E : OriginalFNRealization N inc) (_t : OriginalFNMarkedTransport D n E),
      (∀ k, (E.cuff k).length = (D.cuff k).length) ∧
      E.phase = Function.update D.phase j phase := by
  classical
  let := R.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, _hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  obtain ⟨A, hAΓ, hcov, hAne, htA⟩ := (D.cuff j).exists_actual_hyperbolic_cover hp
  obtain ⟨Q, s, hs, hQA⟩ := realSLMobius_hyperbolic_positive_log_normal_form A
    ((realSLMobius_hyperbolic_iff A hAne).mpr htA)
  obtain ⟨b, _v, hb, _hv, _hv₀, _hneg, μ, H, hMH⟩ :=
    OriginalFNRealization.exists_left_seam_actual_angular_markings D hp j A Q s hs hAΓ hcov hQA
  let a : ℝ := (if b = 0 then 1 else -1) * (2 * Real.pi / (D.cuff j).length.toReal)
  have ha : a ≠ 0 := mul_ne_zero (by split_ifs <;> norm_num)
    (div_pos (mul_pos (by norm_num) Real.pi_pos) (D.cuff j).length_toReal_pos).ne'
  let angle : ℝ := Complex.arg (((D.phase j)⁻¹ * phase : Circle) : ℂ)
  let t := angle / a
  have hat : a * t = angle := by dsimp only [t]; field_simp
  obtain ⟨N, _hN⟩ := exists_hyperbolicSurfaceModel_of_uniformization
    (μ t).X.toNative.toRiemannSurface (NormalizedCoefficientTransport.source_uniformization_toNative
      (μ t).X (hMH t).2.1)
  obtain ⟨Fs, hFs, _hmark, _hclass, E, u, F0, _hmap, _hcomponent, hK, _hcl,
    hproj, hlabel, _hclosed, _htrace, hlength, hfree⟩ :=
    OriginalFNRealization.exists_raw_angular_native_realization R hg hgenus D j hp A Q s hs hAΓ hcov hQA
      (μ t) (H t) t (hMH t).1 (hMH t).2.1 N
  let n := MarkedRiemannSurface.ofSourceRepresentative (R := R) (μ t) Fs hFs
  have hphase (k : Fin (3 * g - 3)) :
      E.phase k = if k = j then D.phase k * Circle.exp (a * t) else D.phase k :=
    OriginalFNRealization.raw_angular_phases_of_topological_pants_matching D j b hb hp A Q s hs hAΓ hcov hQA
      (μ t).X (μ t).marking (H t) t (hMH t).1 (hMH t).2.1 N E hfree F0 hK hproj hlabel k
  refine ⟨n, N, E, u, hlength, funext fun k => ?_⟩
  by_cases hk : k = j
  · subst k
    rw [hphase, ite_eq_left rfl, Function.update_self, hat, Circle.exp_arg]
    exact mul_inv_cancel_left (D.phase j) phase
  · rw [hphase, ite_eq_right hk, Function.update_of_ne hk]

end AngularTwist

/-- Finitely many actual raw angular deformations give a marked target
with any prescribed complete circle-phase vector. The original full cuff
lengths and the complete ordered pants transport are outputs. -/
theorem OriginalFNRealization.exists_marked_target_with_cuff_phases
    (R : ClosedRiemannSurface X) (hg : 1 < g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface}
    (D₀ : OriginalFNRealization M inc) (phases : Fin (3 * g - 3) → Circle) :
    ∃ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_t : OriginalFNMarkedTransport D₀ m D),
      (∀ j, (D.cuff j).length = (D₀.cuff j).length) ∧ D.phase = phases := by
  classical
  have hfill (s : Finset (Fin (3 * g - 3))) :
      ∃ (m : MarkedRiemannSurface.{0, 0} R)
        (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
        (D : OriginalFNRealization N inc) (_t : OriginalFNMarkedTransport D₀ m D),
        (∀ j, (D.cuff j).length = (D₀.cuff j).length) ∧
          ∀ k, D.phase k = if k ∈ s then phases k else D₀.phase k := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨MarkedRiemannSurface.refl R, M, D₀, OriginalFNMarkedTransport.refl D₀,
        fun _ => rfl, fun _ => ?_⟩
      simp only [Finset.notMem_empty, ite_false]
      rfl
    | @insert j s _hjs ih =>
      obtain ⟨m, N, D, t₀₁, hlength, hphases⟩ := ih
      have hmgenus : m.surface.HasGenus g := by
        obtain ⟨e⟩ := hgenus
        exact ⟨m.marking.toHomeomorph.symm.trans e⟩
      obtain ⟨n, P, E, t₁₂, helength, hephase⟩ :=
        AngularTwist.OriginalFNRealization.exists_marked_target_with_one_cuff_phase
          m.surface hg hmgenus D j (phases j)
      refine ⟨originalFNComposedMarkedSurface m n, P, E, t₀₁.comp t₁₂,
        fun k => (helength k).trans (hlength k), ?_⟩
      intro k
      change E.phase k = if k ∈ insert j s then phases k else D₀.phase k
      rw [hephase]
      by_cases hkj : k = j
      · subst k
        simp only [Function.update_self, Finset.mem_insert_self, ite_true]
      · rw [Function.update_of_ne hkj, hphases k]
        simp only [Finset.mem_insert, hkj, false_or]
  obtain ⟨m, N, D, t, hlength, hphases⟩ := hfill Finset.univ
  refine ⟨m, N, D, t, hlength, funext fun k => ?_⟩
  simpa only [Finset.mem_univ, ite_true] using hphases k

/-- There is an actual positively smooth marked target where every
literal original ordered cuff phase is one. -/
theorem OriginalFNRealization.exists_marked_phase_one_target
    (R : ClosedRiemannSurface X) (hg : 1 < g) (hgenus : R.HasGenus g)
    {M : HyperbolicSurfaceModel R.toRiemannSurface} (D₀ : OriginalFNRealization M inc) :
    ∃ (m : MarkedRiemannSurface.{0, 0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_t : OriginalFNMarkedTransport D₀ m D),
      (∀ j, (D.cuff j).length = (D₀.cuff j).length) ∧ ∀ j, D.phase j = 1 := by
  obtain ⟨m, N, D, t, hlength, hphase⟩ := D₀.exists_marked_target_with_cuff_phases R hg hgenus (fun _ => 1)
  exact ⟨m, N, D, t, hlength, fun j => congrFun hphase j⟩

end LowDimensionalTopology.Geometry.Teichmuller
