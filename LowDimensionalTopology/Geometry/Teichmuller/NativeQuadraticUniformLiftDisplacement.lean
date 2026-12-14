module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticHomotopyTrackBound
public import Mathlib.Topology.Homotopy.Lifting

/-!
# One quadratic displacement bound for every actual uniformization

The constant is chosen from the original homotopy-track classes before the
cover is selected. The original homotopy is then lifted from the identity.
Lifting a finite shortest track representative ends at this same lift of the
self-map, by Mathlib's fixed endpoint homotopy lifting theorem. LiZhongQC's
original coefficient-integral equality transports its length exactly.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal NNReal

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces LiZhongQC

universe u

/-- A self-map homotopic to the identity has a lift in every actual
uniformization with uniformly bounded displacement curves for the same
original quadratic differential. The single constant precedes all covering
data, and each curve joins the specified point to its actual lifted image. -/
theorem exists_native_quadratic_uniform_lift_displacement
    {X : Type u} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    (q : HolomorphicQuadraticDifferential R.toRiemannAtlas) (hq : q ≠ 0) :
    letI := R.toRiemannAtlas.toChartedSpace
    letI := R.toRiemannAtlas.isManifold
    ∀ (f : X ≃ₜ X),
      ContinuousMap.Homotopic (f : C(X, X)) (ContinuousMap.id X) →
      ∃ M : ℝ, 0 < M ∧
        ∀ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ))
          (p : UpperHalfPlane → X) (_hp : IsUniformization Γ p),
          ∃ G : C(UpperHalfPlane, UpperHalfPlane),
            (∀ z : UpperHalfPlane, p (G z) = f (p z)) ∧
            ∀ z : UpperHalfPlane, ∃ c : ℝ → ℂ,
              c 0 = (z : ℂ) ∧ c 1 = (G z : ℂ) ∧
              c '' Icc 0 1 ⊆ upperHalf ∧
              (∃ K : ℝ≥0, LipschitzOnWith K c (Icc 0 1)) ∧
              (∫⁻ t in Ioo (0 : ℝ) 1,
                phiDensity (utm_liftQD (q : X → ℂ → ℂ) p) (c t) * ‖deriv c t‖ₑ) ≤
                  ENNReal.ofReal M := by
  let := R.toRiemannAtlas.toChartedSpace
  let := R.toRiemannAtlas.isManifold
  intro f hhom
  obtain ⟨F⟩ := hhom.symm
  obtain ⟨M, hM, htracks⟩ := exists_native_quadratic_bounded_homotopy_tracks R q hq f F
  refine ⟨M, hM, fun Γ p hp => ?_⟩
  let H : C(unitInterval × UpperHalfPlane, X) :=
    ⟨fun x => F (x.1, p x.2),
      F.continuous.comp (continuous_fst.prodMk (hp.1.continuous.comp continuous_snd))⟩
  have hH0 : ∀ z, H (0, z) = p (ContinuousMap.id UpperHalfPlane z) := by
    intro z
    simp [H]
  let Hlift := hp.1.liftHomotopy H (ContinuousMap.id UpperHalfPlane) hH0
  have hprojection (t : unitInterval) (z : UpperHalfPlane) :
      p (Hlift (t, z)) = F (t, p z) :=
    congrFun (hp.1.liftHomotopy_lifts H (ContinuousMap.id UpperHalfPlane) hH0) (t, z)
  have hzero (z : UpperHalfPlane) : Hlift (0, z) = z :=
    hp.1.liftHomotopy_zero H (ContinuousMap.id UpperHalfPlane) hH0 z
  let G : C(UpperHalfPlane, UpperHalfPlane) :=
    ⟨fun z => Hlift (1, z), Hlift.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨G, ?_, fun z => ?_⟩
  · intro z
    change p (Hlift (1, z)) = f (p z)
    rw [hprojection]
    simp
  · obtain ⟨β, hβhom, hβbound⟩ := htracks (p z)
    have hβfinite : phiLengthPath (q : X → ℂ → ℂ) β < ⊤ :=
      hβbound.trans_lt ENNReal.ofReal_lt_top
    have hβ0 : (β : C(unitInterval, X)) 0 = p z := β.source
    have htrack0 : (F.evalAt (p z) : C(unitInterval, X)) 0 = p z :=
      (F.evalAt (p z)).source
    let B : C(unitInterval, UpperHalfPlane) :=
      hp.1.liftPath (β : C(unitInterval, X)) z hβ0
    have hB0 : B 0 = z := hp.1.liftPath_zero _ z hβ0
    have hBlift (t : unitInterval) : p (B t) = β t :=
      congrFun (hp.1.liftPath_lifts _ z hβ0) t
    let T : C(unitInterval, UpperHalfPlane) :=
      ⟨fun t => Hlift (t, z), Hlift.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have hcanonical : T = hp.1.liftPath (F.evalAt (p z) : C(unitInterval, X)) z htrack0 :=
      (hp.1.eq_liftPath_iff' htrack0).2 ⟨funext (fun t => hprojection t z), hzero z⟩
    have hB1 : B 1 = G z :=
      (hp.1.liftPath_apply_one_eq_of_homotopicRel hβhom z hβ0 htrack0).trans
        (congrArg (fun K : C(unitInterval, UpperHalfPlane) => K 1) hcanonical.symm)
    obtain ⟨hLip, hlength⟩ := utm_length_lift q.property hp β B hBlift hβfinite
    let c : ℝ → ℂ := fun t => (B (Set.projIcc 0 1 zero_le_one t) : ℂ)
    refine ⟨c, ?_, ?_, ?_, hLip, hlength.trans_le hβbound⟩
    · dsimp only [c]
      rw [Set.projIcc_left]
      change (B (0 : unitInterval) : ℂ) = (z : ℂ)
      exact congrArg (fun w : UpperHalfPlane => (w : ℂ)) hB0
    · dsimp only [c]
      rw [Set.projIcc_right]
      change (B (1 : unitInterval) : ℂ) = (G z : ℂ)
      exact congrArg (fun w : UpperHalfPlane => (w : ℂ)) hB1
    · rintro _ ⟨t, _ht, rfl⟩
      exact (B _).im_pos

end LowDimensionalTopology.Geometry.Teichmuller
