/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MarkedTwistCoreLength

/-! One actual smooth-marked family for all coordinates of the twist spectrum. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces Surfaces.HandlePresentation Hyperbolic Fuchsian MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open AngularTwist
local notation "Deck" => SL(2, ℝ)

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)

variable {M : HyperbolicSurfaceModel R.toRiemannSurface}
variable (q : OriginalClosedGeodesic M)
variable (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
variable {Γ : Subgroup Deck}
variable (hp : let := R.toRiemannAtlas.toChartedSpace; LiZhongQC.IsUniformization Γ M.halfPlaneCover)
variable (A Q : Deck) (s : ℝ) (hs : 0 < s) (hAΓ : A ∈ Γ)
variable (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
variable (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))

include hq hp hAΓ hcov hQA in
set_option backward.isDefEq.respectTransparency false in
/-- A single family of marked structures realizes the twist in all loop classes.
It preserves the lengths of the core and the disjoint simple curves, and its
lifts give conjugated periods for every essential loop. -/
theorem exists_marked_twist_family :
    let p := LiZhongQC.adjustProjection M.halfPlaneCover Q
    let G := Γ.map (MulAut.conj Q).toMonoidHom
    ∃ (T : ℝ → TeichmullerSpace.{0, 0} R) (F : ℝ → (ℍ ≃ₜ ℍ)),
      (∀ t, IsAngularPlaneLift p s hs t (F t)) ∧
      (∀ t, markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus q.toLoop (T t) =
        q.length.toReal) ∧
      (∀ r : OriginalClosedGeodesic M,
        Function.Injective (r.periodic.lift : AddCircle (1 : ℝ) → X) →
        Disjoint (range q.curve) (range r.curve) →
        ∀ t, markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus r.toLoop (T t) =
          r.length.toReal) ∧
      (∀ b : LiZhongQC.Loop X, ¬ IsNullHomotopicLoop b →
        ∀ D ∈ G, LiZhongQC.Covers p D b →
          ∀ t, ∃ E : Deck, (∀ z : ℍ, F t (D • z) = E • F t z) ∧
            markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus b (T t) =
              LiZhongQC.translationLength E) := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.t2Space
  let p := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let G := Γ.map (MulAut.conj Q).toMonoidHom
  have hpQ : LiZhongQC.IsUniformization G p := LiZhongQC.adjustProjection_isUniformization hp Q
  let : Countable G :=
    (LiZhongQC.h36p_countable (LiZhongQC.utm_x2_isFuchsian hpQ)).to_subtype
  have hsep := originalCuff_angular_one_support_of_covers q hq hp A Q s hs hAΓ hcov hQA
  obtain ⟨m, F, hm⟩ := exists_actual_angular_marked_family R hpQ (canonicalBandWidth s hs) s hsep
  choose n hn hlen using fun t =>
    exists_native_marking_deck_lengths R hg hgenus hpQ (m t) (F t) (hm t).2.1
  refine ⟨fun t => TeichmullerSpace.mk (n t), F, ?_, ?_, ?_, ?_⟩
  · intro t
    exact originalCuff_isAngularPlaneLift q hq hp A Q s hs hAΓ hcov hQA
      (m t).X (m t).marking (F t) t (hm t).1 (hm t).2.1
  · intro t
    exact markedGeodesicLength_twist_core R hg hgenus q hq hp A Q s hs hAΓ hcov hQA
      t (m t) (F t) (hm t).1 (hm t).2.1 (n t) (hn t)
  · intro r hr hd t
    exact originalDisjointGeodesic_marked_length_of_raw_coefficient R hg hgenus
      q r hq hr hd hp A Q s hs hAΓ hcov hQA t (m t) (n t) (hn t) (hm t).2.2.2
  · intro b hb D hD hcovD t
    exact hlen t b hb D hD hcovD

end LowDimensionalTopology.Geometry.Teichmuller
