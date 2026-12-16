/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNSelfMarkingShift
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNThreeBlockData
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNTwistCurve

/-! A positive smooth self marking with its genuine ordered pants transport,
one signed full-angle value at the identity, and the actual once-twisted
free class supplies the original global signed Dehn length-shift contract.
Both possible annular orientations are retained in the resulting sign. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation TeichmullerSpace

private theorem markedLength_eq_of_free
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {α β : LiZhongQC.Loop X} (hfree : LiZhongQC.FreelyHomotopic α β)
    (q : TeichmullerSpace.{0,0} R) :
    markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus α q =
      markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus β q := by
  refine Quotient.inductionOn q ?_
  intro n
  exact congrArg ENNReal.toReal (LiZhongQC.s30b_fhl_congr _
    (LiZhongQC.s30b_fh_map n.markingMap.continuous hfree))

set_option backward.isDefEq.respectTransparency false in
private theorem selfMarking_length_covariance
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (f : SmoothSurfaceEquiv R.toRiemannSurface R.toRiemannSurface)
    (hf : PreservesComplexOrientation R.toRiemannAtlas R.toRiemannAtlas f.toHomeomorph)
    (α β : LiZhongQC.Loop X)
    (hfree : LiZhongQC.FreelyHomotopic
      ⟨f.toHomeomorph α.1, α.2.map f.toHomeomorph.continuous⟩ β)
    (q : TeichmullerSpace.{0,0} R) :
    markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus α
        (originalFNSelfMarkingAction R hg hgenus f hf q) =
      markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus β q := by
  refine Quotient.inductionOn q ?_
  intro n
  exact (congrArg (markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus α)
    (originalFNSelfMarkingAction_mk R hg hgenus f hf n)).trans
      (markedGeodesicLength_composed_of_freelyHomotopic R (Nat.succ_le_of_lt hg) hgenus
        (originalFNSelfMarkedSurface R f hf) hgenus α β hfree n)

private theorem selfMarking_inverse_length_covariance
    {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    (f : SmoothSurfaceEquiv R.toRiemannSurface R.toRiemannSurface)
    (hf : PreservesComplexOrientation R.toRiemannAtlas R.toRiemannAtlas f.toHomeomorph)
    (α β : LiZhongQC.Loop X)
    (hfree : LiZhongQC.FreelyHomotopic
      ⟨f.toHomeomorph.symm α.1, α.2.map f.toHomeomorph.symm.continuous⟩ β)
    (q : TeichmullerSpace.{0,0} R) :
    markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus α
        ((originalFNSelfMarkingAction R hg hgenus f hf).symm q) =
      markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus β q := by
  let αinv : LiZhongQC.Loop X :=
    ⟨f.toHomeomorph.symm α.1, α.2.map f.toHomeomorph.symm.continuous⟩
  have hcancel : LiZhongQC.FreelyHomotopic
      ⟨f.toHomeomorph αinv.1, αinv.2.map f.toHomeomorph.continuous⟩ α :=
    LiZhongQC.s30b_fh_of_eq fun t => f.toHomeomorph.apply_symm_apply (α.2 t)
  have h := selfMarking_length_covariance R hg hgenus f hf αinv α hcancel
    ((originalFNSelfMarkingAction R hg hgenus f hf).symm q)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm.trans (markedLength_eq_of_free R hg hgenus hfree q)

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
    {g : ℕ} (hg : 1 < g) (hgenus : R.HasGenus g)
    {e : X ≃ₜ PolygonQuotient g}
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (hA : ∀ m, Nonempty (NormalizedCanonicalFuchsianModel (R := R) hg e m))
    (D₀ : OriginalFNRealization M inc) (B : OriginalFNThreeBlockData D₀)
    (φ : C(nativeFrickeImage hA, Fin (3*g-3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3*g-3) → ℝ))
    (hφ : ∀ (m : MarkedRiemannSurface.{0,0} R)
      (N : HyperbolicSurfaceModel m.surface.toRiemannSurface)
      (D : OriginalFNRealization N inc) (_transport : OriginalFNMarkedTransport D₀ m D)
      (j : Fin (3*g-3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk m),
        ⟨TeichmullerSpace.mk m, rfl⟩⟩ j = D.phase j)
    (hΘ : ∀ j, Circle.exp ∘ (fun t => Θ t j) = fun t => φ t j)

local notation "T" => TeichmullerSpace R
local notation "I" => Fin (3*g-3)
local notation "H" => nativeFrickeHomeomorph hA
local notation "F" => originalFNRealCoordinateMap R hg hgenus hA D₀ Θ

include hφ hΘ in
private theorem originalFN_curve_shift_of_coordinates
    (Q : T → T) (j : I) (δ : ℝ)
    (hQ : let := nativeFrickeTopology hA
      ∀ q : T, (F (H (Q q))).1 = (F (H q)).1 ∧
        ∀ k, Θ (H (Q q)) k = Θ (H q) k + (if k = j then δ else 0))
    (t₀ : nativeFrickeImage hA)
    (γ : let := nativeFrickeTopology hA; C(ℝ, T))
    (hγ : let := nativeFrickeTopology hA
      ∀ s : ℝ, F (H (γ s)) =
        ((F t₀).1, Function.update (F t₀).2 j ((F t₀).2 j + s))) :
    let := nativeFrickeTopology hA
    ∀ s : ℝ, Q (γ s) = γ (s + δ) := by
  let := nativeFrickeTopology hA
  change ∀ s : ℝ, Q (γ s) = γ (s + δ)
  intro s
  apply (H).injective
  apply (originalFNRealCoordinateMap_isHomeomorph_proved
    R hg hgenus hA D₀ φ Θ hφ hΘ).injective
  apply Prod.ext
  · exact (hQ (γ s)).1.trans
      ((congrArg Prod.fst (hγ s)).trans (congrArg Prod.fst (hγ (s + δ))).symm)
  · funext k
    have hs : Θ (H (γ s)) k = Function.update (F t₀).2 j ((F t₀).2 j + s) k :=
      congrArg (fun y => y.2 k) (hγ s)
    have ht : Θ (H (γ (s + δ))) k =
        Function.update (F t₀).2 j ((F t₀).2 j + (s + δ)) k :=
      congrArg (fun y => y.2 k) (hγ (s + δ))
    have hshift := (hQ (γ s)).2 k
    change Θ (H (Q (γ s))) k = Θ (H (γ (s + δ))) k
    by_cases hk : k = j
    · subst k
      simp only [Function.update_self] at hs ht
      simp only [ite_true] at hshift
      linarith only [hs, ht, hshift]
    · simp only [Function.update_of_ne hk] at hs ht
      simp only [hk, ite_false, add_zero] at hshift
      exact hshift.trans (hs.trans ht.symm)

include hφ hΘ in
set_option backward.isDefEq.respectTransparency false in
/-- A genuine self marking and one identity-marking angular full turn for
each cuff give the complete original signed Dehn length-shift proposition.
The supplied free class may use the marking or its inverse. -/
theorem originalFNSignedDehnLengthShift_of_selfMarkings
    (hdata : ∀ j : I,
      ∃ (f : SmoothSurfaceEquiv R.toRiemannSurface R.toRiemannSurface)
        (hf : PreservesComplexOrientation R.toRiemannAtlas R.toRiemannAtlas f.toHomeomorph),
        let mF := originalFNSelfMarkedSurface R f hf
        ∃ (_tf : OriginalFNMarkedTransport D₀ mF D₀) (ε : ℝ),
          (ε = 1 ∨ ε = -1) ∧
          (∀ k, Θ (H (TeichmullerSpace.mk mF)) k =
            Θ (H (basePoint R)) k + (if k = j then ε * (2 * Real.pi) else 0)) ∧
          (LiZhongQC.FreelyHomotopic
            ⟨f.toHomeomorph (B.tau0 j).toLoop.1, (B.tau0 j).toLoop.2.map f.toHomeomorph.continuous⟩
            (B.tau1 j).toLoop ∨
           LiZhongQC.FreelyHomotopic
            ⟨f.toHomeomorph.symm (B.tau0 j).toLoop.1,
              (B.tau0 j).toLoop.2.map f.toHomeomorph.symm.continuous⟩ (B.tau1 j).toLoop)) :
    letI := nativeFrickeTopology hA
    ∃ ε : Fin (3 * g - 3) → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
      ∀ (t₀ : nativeFrickeImage hA) (j : Fin (3 * g - 3))
        (γ : C(ℝ, TeichmullerSpace.{0, 0} R)),
        (∀ s : ℝ,
          originalFNRealCoordinateMap R hg hgenus hA D₀ Θ
            (nativeFrickeHomeomorph hA (γ s)) =
              ((originalFNRealCoordinateMap R hg hgenus hA D₀ Θ t₀).1,
                Function.update
                  (originalFNRealCoordinateMap R hg hgenus hA D₀ Θ t₀).2 j
                  ((originalFNRealCoordinateMap R hg hgenus hA D₀ Θ t₀).2 j + s))) →
        ∀ s : ℝ,
          frickeGeodesicLength R hg hgenus hA (B.tau1 j).toLoop
            (nativeFrickeHomeomorph hA (γ s)) =
          frickeGeodesicLength R hg hgenus hA (B.tau0 j).toLoop
            (nativeFrickeHomeomorph hA (γ (s + ε j * (2 * Real.pi)))) := by
  let := nativeFrickeTopology hA
  have hsingle (j : I) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ (t₀ : nativeFrickeImage hA) (γ : C(ℝ, T)),
        (∀ s : ℝ, F (H (γ s)) =
          ((F t₀).1, Function.update (F t₀).2 j ((F t₀).2 j + s))) →
        ∀ s : ℝ,
          frickeGeodesicLength R hg hgenus hA (B.tau1 j).toLoop (H (γ s)) =
          frickeGeodesicLength R hg hgenus hA (B.tau0 j).toLoop
            (H (γ (s + ε * (2 * Real.pi)))) := by
    obtain ⟨f, hf, tf, ε, hε, hbase, hfree⟩ := hdata j
    let P := originalFNSelfMarkingAction R hg hgenus f hf
    have hglobal := originalFNSelfMarkingAction_global_coordinates
      R hg hgenus hA D₀ φ Θ hφ hΘ f hf tf
      (fun k => if k = j then ε * (2 * Real.pi) else 0) hbase
    rcases hfree with hfree | hfree
    · refine ⟨ε, hε, ?_⟩
      intro t₀ γ hγ s
      have hpoint := originalFN_curve_shift_of_coordinates R hg hgenus hA D₀ φ Θ hφ hΘ
        P j (ε * (2 * Real.pi)) hglobal t₀ γ hγ s
      have hlength := selfMarking_length_covariance R hg hgenus f hf
        (B.tau0 j).toLoop (B.tau1 j).toLoop hfree (γ s)
      change markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus (B.tau1 j).toLoop
          ((H).symm (H (γ s))) =
        markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus (B.tau0 j).toLoop
          ((H).symm (H (γ (s + ε * (2 * Real.pi)))))
      rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
      exact hlength.symm.trans
        (congrArg (markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus (B.tau0 j).toLoop) hpoint)
    · have hneg : -ε = 1 ∨ -ε = -1 := by
        rcases hε with rfl | rfl <;> simp
      refine ⟨-ε, hneg, ?_⟩
      intro t₀ γ hγ s
      have hinv : ∀ q : T, (F (H (P.symm q))).1 = (F (H q)).1 ∧
          ∀ k, Θ (H (P.symm q)) k = Θ (H q) k +
            (if k = j then -ε * (2 * Real.pi) else 0) := by
        intro q
        have h := hglobal (P.symm q)
        rw [Equiv.apply_symm_apply] at h
        refine ⟨h.1.symm, ?_⟩
        intro k
        have hk := h.2 k
        by_cases hkj : k = j
        · simp only [hkj, ite_true] at hk ⊢
          linarith only [hk]
        · simp only [hkj, ite_false, add_zero] at hk ⊢
          exact hk.symm
      have hpoint := originalFN_curve_shift_of_coordinates R hg hgenus hA D₀ φ Θ hφ hΘ
        P.symm j (-ε * (2 * Real.pi)) hinv t₀ γ hγ s
      have hlength := selfMarking_inverse_length_covariance R hg hgenus f hf
        (B.tau0 j).toLoop (B.tau1 j).toLoop hfree (γ s)
      change markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus (B.tau1 j).toLoop
          ((H).symm (H (γ s))) =
        markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus (B.tau0 j).toLoop
          ((H).symm (H (γ (s + -ε * (2 * Real.pi)))))
      rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
      exact hlength.symm.trans
        (congrArg (markedGeodesicLength R (Nat.succ_le_of_lt hg) hgenus (B.tau0 j).toLoop) hpoint)
  choose ε hε hshift using hsingle
  exact ⟨ε, hε, fun t₀ j γ hγ s => hshift j t₀ γ hγ s⟩

end LowDimensionalTopology.Geometry.Teichmuller
