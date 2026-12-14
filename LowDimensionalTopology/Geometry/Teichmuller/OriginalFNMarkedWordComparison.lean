/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFixedWordConjugacy
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNGivenWordRealBranch

/-! Full real original angles force genuine same-word peripheral covering
comparisons on the two sides to be the same projective transformation.
The simultaneous two-word comparison maps remain explicit geometric
inputs to this intermediate consumer, not additional original FN axioms. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius LiZhongQC Fuchsian
variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g}

/-- For the SAME supplied genuine fixed source words, equality of the
original FULL real angle removes every relative deck-period ambiguity
between the two simultaneous peripheral-word comparisons. -/
theorem OriginalFNRealization.given_fixed_word_comparisons_eq_of_full_angle
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc) (hgenus : R.HasGenus g)
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ n : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA n))
    (φ : C(nativeFrickeImage hA, Fin (3 * g - 3) → Circle))
    (Θ : C(nativeFrickeImage hA, Fin (3 * g - 3) → ℝ))
    (hφ : ∀ (n : MarkedRiemannSurface.{0, 0} R)
      (P : HyperbolicSurfaceModel n.surface.toRiemannSurface)
      (D : OriginalFNRealization P inc) (_t : OriginalFNMarkedTransport D₀ n D)
      (j : Fin (3 * g - 3)),
      φ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk n),
        ⟨TeichmullerSpace.mk n, rfl⟩⟩ j = D.phase j)
    (hΘ : ∀ j, Circle.exp ∘ (fun x => Θ x j) = fun x => φ x j)
    (j : Fin (3 * g - 3))
    (w : FreeGroup (StandardLabels g)) (v : Fin 2 → FreeGroup (StandardLabels g))
    (hgeometry : ∀ (n : MarkedRiemannSurface.{0, 0} R)
      (P : NormalizedCanonicalFuchsianModel hg e n),
      ∃ (D : OriginalFNRealization P.model inc) (_t : OriginalFNMarkedTransport D₀ n D),
        let A := FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) w
        ∃ (hA : realSLMobius A ≠ 1) (htA : 4 < (Matrix.trace A.val) ^ 2),
          Covers P.model.halfPlaneCover A (D.cuff j).toLoop ∧
          ∀ s : Fin 2,
            let B := FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) (v s)
            ∃ (hB : realSLMobius B ≠ 1) (htB : 4 < (Matrix.trace B.val) ^ 2)
              (u z : ℍ) (N : HalfPlaneLine),
              P.model.halfPlaneCover u = (D.foot (j, s)).val ∧ u ≠ z ∧
              (hHyperbolicAxis A hA htA).OrthogonalAt N u ∧
              (hHyperbolicAxis B hB htB).OrthogonalAt N z ∧
              hHyperbolicAxis A hA htA ≠ hHyperbolicAxis B hB htB)
    (μ ν : MarkedRiemannSurface.{0, 0} R)
    (P : NormalizedCanonicalFuchsianModel hg e μ)
    (Q : NormalizedCanonicalFuchsianModel hg e ν)
    (C : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hCmain : ∀ c, realSLMobius (C c *
        FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) w * (C c)⁻¹) =
      realSLMobius (FreeGroup.lift (fun s => Q.matrices ((edgeLabelEquiv g).symm s)) w))
    (hCneighbor : ∀ c, realSLMobius (C c *
        FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) (v c) * (C c)⁻¹) =
      realSLMobius (FreeGroup.lift (fun s => Q.matrices ((edgeLabelEquiv g).symm s)) (v c)))
    (hangle : Θ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk μ),
        ⟨TeichmullerSpace.mk μ, rfl⟩⟩ j =
      Θ ⟨finiteFrickeCoordinates hA (TeichmullerSpace.mk ν),
        ⟨TeichmullerSpace.mk ν, rfl⟩⟩ j) :
    realSLMobius (C 0) = realSLMobius (C 1) := by
  classical
  obtain ⟨ψ, k, _hψa, _hψexp, _hshift, heq, hformula⟩ :=
    D₀.exists_fixed_word_real_twist_compatible_branch_of_geometry
      hgenus hA hAlt φ Θ hφ hΘ j w v hgeometry
  let S := FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) w
  let T := FreeGroup.lift (fun s => Q.matrices ((edgeLabelEquiv g).symm s)) w
  let B := fun c : Fin 2 => FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) (v c)
  let D := fun c : Fin 2 => FreeGroup.lift (fun s => Q.matrices ((edgeLabelEquiv g).symm s)) (v c)
  obtain ⟨DP, _tP, hS, htS, _hcovS, hfeetS⟩ := hgeometry μ P
  obtain ⟨DQ, _tQ, hT, htT, _hcovT, hfeetT⟩ := hgeometry ν Q
  choose hB htB u z N _hu _hne ho hbo haxes using hfeetS
  choose hD htD _ut _zt _Nt _hut _hnet _hot _hbot haxesT using hfeetT
  obtain ⟨ε, W, E, hε, _hW, _hE, _hC, _hL, hnear⟩ :=
    exists_canonicalLocal_analytic_all_word_parameters P P.canonicalLastPairAxisAlternation w htS
  let x := flattenFirstBookData P.firstBookCoordinates
  have hn := hnear.self_of_nhds
  obtain ⟨q₀, hq₀, hraw⟩ := hn.2.2.2 μ P P.canonicalLastPairAxisAlternation rfl w
  let q := ε * q₀
  let p := rawHyperbolicEigenPlus (ε • W x w)
  let m := rawHyperbolicEigenMinus (ε • W x w)
  let E₀ := E x
  have hq : q ≠ 0 := mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num) hq₀
  have hm : 0 < m := hn.1
  have hgap : m < p := hn.2.1
  have hdiag : E₀⁻¹.val * (q • S.val) * E₀.val = !![p, 0; 0, m] := by
    have hw : ε • W x w = q • S.val := by
      simpa only [smul_smul] using congrArg (fun V => ε • V) hraw
    have hd : E₀⁻¹.val * (ε • W x w) * E₀.val = !![p, 0; 0, m] := hn.2.2.1
    rw [hw] at hd
    exact hd
  let E₁ := C 0 * E₀
  obtain ⟨r, hr, hdiagT⟩ := raw_positive_frame_conjugate S T E₀ (C 0) q p m hq hdiag (hCmain 0)
  have hψS := hformula μ P E₀ q p m hq hm hgap hdiag
  have hψT := hformula ν Q E₁ r p m hr hm hgap hdiagT
  have hhS (c : Fin 2) := raw_parameter_commonFoot_height S (B c) E₀ hS htS (hB c) (htB c)
    (u c) (N c) (ho c) ⟨z c, hbo c⟩ (haxes c) (q • S.val) (B c).val q 1 p m
    hq rfl one_ne_zero (by simp) hm hgap hdiag
  have hhT (c : Fin 2) :
      (E₁⁻¹ • (C c • u c)).im =
        Real.sqrt (-(E₁⁻¹.val * (D c).val * E₁.val) 0 1 /
          (E₁⁻¹.val * (D c).val * E₁.val) 1 0) := by
    let L := (N c).realGLMap (Matrix.SpecialLinearGroup.mapGL ℝ (C c))
    have hNS : (C c • · : ℍ → ℍ) '' (N c).carrier = L.carrier :=
      ((N c).realGLMap_carrier _).symm
    have hMS := actual_axis_image_of_projective_conjugacy S T (C c) hS hT htS htT (Or.inl (hCmain c))
    have hMB := actual_axis_image_of_projective_conjugacy (B c) (D c) (C c)
      (hB c) (hD c) (htB c) (htD c) (Or.inl (hCneighbor c))
    have horthS : (hHyperbolicAxis T hT htT).OrthogonalAt L (C c • u c) :=
      (hHyperbolicAxis S hS htS).orthogonalAt_isometry_image (N c) _ _ (C c • ·)
        (hSLIsometry (C c)).isometry hMS hNS (ho c)
    have horthB : (hHyperbolicAxis (D c) (hD c) (htD c)).Orthogonal L :=
      (hHyperbolicAxis (B c) (hB c) (htB c)).orthogonal_isometry_image (N c) _ _ (C c • ·)
        (hSLIsometry (C c)).isometry hMB hNS ⟨z c, hbo c⟩
    exact (raw_parameter_commonFoot_height T (D c) E₁ hT htT (hD c) (htD c)
      (C c • u c) L horthS horthB (haxesT c) (r • T.val) (D c).val r 1 p m
      hr rfl one_ne_zero (by simp) hm hgap hdiagT).2.2
  have hψeq : ψ (flattenFirstBookData P.firstBookCoordinates) =
      ψ (flattenFirstBookData Q.firstBookCoordinates) := by
    let xP : nativeFrickeImage hA := ⟨_, ⟨TeichmullerSpace.mk μ, finiteFrickeCoordinates_eq_model hA P⟩⟩
    let xQ : nativeFrickeImage hA := ⟨_, ⟨TeichmullerSpace.mk ν, finiteFrickeCoordinates_eq_model hA Q⟩⟩
    apply (heq xP xQ).mp
    simpa only [finiteFrickeCoordinates_eq_model hA P, finiteFrickeCoordinates_eq_model hA Q] using hangle
  have hvalS : ψ x = 2 * Real.pi / Real.log (p / m) *
      (Real.log (E₀⁻¹ • u 1).im - Real.log (E₀⁻¹ • u 0).im) := by
    rw [hψS]
    change 2 * Real.pi / Real.log (p / m) *
      (Real.log (Real.sqrt (-(E₀⁻¹.val * (B 1).val * E₀.val) 0 1 /
        (E₀⁻¹.val * (B 1).val * E₀.val) 1 0)) -
      Real.log (Real.sqrt (-(E₀⁻¹.val * (B 0).val * E₀.val) 0 1 /
        (E₀⁻¹.val * (B 0).val * E₀.val) 1 0))) = _
    rw [← (hhS 0).2.2, ← (hhS 1).2.2]
  have hvalT : ψ (flattenFirstBookData Q.firstBookCoordinates) =
      2 * Real.pi / Real.log (p / m) *
        (Real.log (E₁⁻¹ • (C 1 • u 1)).im - Real.log (E₁⁻¹ • (C 0 • u 0)).im) := by
    rw [hψT]
    change 2 * Real.pi / Real.log (p / m) *
      (Real.log (Real.sqrt (-(E₁⁻¹.val * (D 1).val * E₁.val) 0 1 /
        (E₁⁻¹.val * (D 1).val * E₁.val) 1 0)) -
      Real.log (Real.sqrt (-(E₁⁻¹.val * (D 0).val * E₁.val) 0 1 /
        (E₁⁻¹.val * (D 0).val * E₁.val) 1 0))) = _
    rw [← hhT 0, ← hhT 1]
  have hcoef : 2 * Real.pi / Real.log (p / m) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      (Real.log_pos ((one_lt_div hm).mpr hgap)).ne'
  have hsep : Real.log (E₁⁻¹ • (C 1 • u 1)).im - Real.log (E₁⁻¹ • (C 0 • u 0)).im =
      Real.log (E₀⁻¹ • u 1).im - Real.log (E₀⁻¹ • u 0).im := by
    apply mul_left_cancel₀ hcoef
    exact hvalT.symm.trans (hψeq.symm.trans hvalS)
  let A := fun c : Fin 2 => E₁⁻¹ * C c * E₀
  let a := Real.log (p / m) / 2
  have ha : 0 < a := div_pos (Real.log_pos ((one_lt_div hm).mpr hgap)) (by norm_num)
  have hclock (c : Fin 2) :
      realSLMobius (A c * hLogDilationSL a * (A c)⁻¹) = realSLMobius (hLogDilationSL a) :=
    raw_positive_frames_conjugacy_clock S T E₀ E₁ (C c) q r p m p m hq hr
      hm hgap hm hgap hdiag hdiagT (hCmain c)
  have hmap (c : Fin 2) : A c • (E₀⁻¹ • u c) = E₁⁻¹ • (C c • u c) := by
    dsimp only [A]
    simp only [mul_smul, smul_inv_smul]
  have he := positive_dilation_conjugators_eq_of_real_foot_separation (A 0) (A 1) a a ha ha
    (hclock 0) (hclock 1) (E₀⁻¹ • u 0) (E₀⁻¹ • u 1)
    (E₁⁻¹ • (C 0 • u 0)) (E₁⁻¹ • (C 1 • u 1)) (hmap 0) (hmap 1) hsep
  calc
    realSLMobius (C 0) = realSLMobius E₁ * realSLMobius (A 0) * (realSLMobius E₀)⁻¹ := by
      simp only [A, map_mul, map_inv]
      group
    _ = realSLMobius E₁ * realSLMobius (A 1) * (realSLMobius E₀)⁻¹ := by rw [he]
    _ = realSLMobius (C 1) := by
      simp only [A, map_mul, map_inv]
      group

end LowDimensionalTopology.Geometry.Teichmuller
