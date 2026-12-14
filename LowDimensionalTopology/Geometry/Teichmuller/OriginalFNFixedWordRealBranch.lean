/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNRawRealTwist
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNFixedSelectedFootWords
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNGeometricPhase
public import LowDimensionalTopology.Geometry.Teichmuller.NativeFrickeDomain
public import LowDimensionalTopology.Geometry.Teichmuller.CanonicalLastPairAxisAlternationProof

/-! A real analytic branch is constructed from the SAME fixed original
main word and two neighboring words. Its pointwise value is the genuine
real common-foot separation, independent of positive frame and raw scales.
No angular-branch or mapping-class certificate is an input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped UpperHalfPlane Topology

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation Hyperbolic Mobius LiZhongQC

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    {g : ℕ} {hg : 1 < g} {e : X ≃ₜ PolygonQuotient g}

private structure FixedWordFrame
    (R : ClosedRiemannSurface X) (hg : 1 < g) (e : X ≃ₜ PolygonQuotient g)
    (w : FreeGroup (StandardLabels g)) (v : Fin 2 → FreeGroup (StandardLabels g))
    (x : Fin (6 * g - 6) → ℝ) where
  W : Matrix (Fin 2) (Fin 2) ℝ
  V : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  E : Matrix.SpecialLinearGroup (Fin 2) ℝ
  p : ℝ
  m : ℝ
  hm : 0 < m
  hgap : m < p
  diag : E⁻¹.val * W * E.val = !![p, 0; 0, m]
  word_eq : ∀ (n : MarkedRiemannSurface.{0, 0} R)
    (P : NormalizedCanonicalFuchsianModel hg e n),
    Unproved.Teichmuller.CanonicalLastPairAxisAlternation P →
    flattenFirstBookData P.firstBookCoordinates = x →
    ∃ (q : ℝ) (r : Fin 2 → ℝ), q ≠ 0 ∧ (∀ s, r s ≠ 0) ∧
      W = q • (FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) w).val ∧
      ∀ s, V s = r s •
        (FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) (v s)).val

private def FixedWordFrame.angle {w : FreeGroup (StandardLabels g)}
    {v : Fin 2 → FreeGroup (StandardLabels g)} {x : Fin (6 * g - 6) → ℝ}
    (F : FixedWordFrame R hg e w v x) : ℝ :=
  let C := fun s => F.E⁻¹.val * F.V s * F.E.val
  2 * Real.pi / Real.log (F.p / F.m) *
    (Real.log (Real.sqrt (-C 1 0 1 / C 1 1 0)) -
      Real.log (Real.sqrt (-C 0 0 1 / C 0 1 0)))

private theorem FixedWordFrame.angle_eq_height
    {w : FreeGroup (StandardLabels g)} {v : Fin 2 → FreeGroup (StandardLabels g)}
    {x : Fin (6 * g - 6) → ℝ} (F : FixedWordFrame R hg e w v x)
    {n : MarkedRiemannSurface.{0, 0} R} (P : NormalizedCanonicalFuchsianModel hg e n)
    (hP : Unproved.Teichmuller.CanonicalLastPairAxisAlternation P)
    (hx : flattenFirstBookData P.firstBookCoordinates = x)
    (S : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (B : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hSdef : S = FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) w)
    (hBdef : ∀ s, B s = FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) (v s))
    (hS : realSLMobius S ≠ 1) (htS : 4 < (Matrix.trace S.val) ^ 2)
    (hB : ∀ s, realSLMobius (B s) ≠ 1) (htB : ∀ s, 4 < (Matrix.trace (B s).val) ^ 2)
    (u : Fin 2 → ℍ) (N : Fin 2 → HalfPlaneLine)
    (horthS : ∀ s, (hHyperbolicAxis S hS htS).OrthogonalAt (N s) (u s))
    (horthB : ∀ s, (hHyperbolicAxis (B s) (hB s) (htB s)).Orthogonal (N s))
    (haxes : ∀ s, hHyperbolicAxis S hS htS ≠ hHyperbolicAxis (B s) (hB s) (htB s)) :
    ∃ (q : ℝ), q ≠ 0 ∧ F.W = q • S.val ∧
      F.angle = 2 * Real.pi / Real.log (F.p / F.m) *
        (Real.log (F.E⁻¹ • u 1).im - Real.log (F.E⁻¹ • u 0).im) := by
  obtain ⟨q, r, hq, hr, hW, hV⟩ := F.word_eq n P hP hx
  rw [← hSdef] at hW
  have hVs (s : Fin 2) : F.V s = r s • (B s).val := by rw [hBdef]; exact hV s
  have hh (s : Fin 2) := raw_parameter_commonFoot_height S (B s) F.E hS htS (hB s) (htB s)
    (u s) (N s) (horthS s) (horthB s) (haxes s) F.W (F.V s) q (r s) F.p F.m
    hq hW (hr s) (hVs s) F.hm F.hgap F.diag
  refine ⟨q, hq, hW, ?_⟩
  dsimp only [FixedWordFrame.angle]
  rw [← (hh 0).2.2, ← (hh 1).2.2]

private theorem FixedWordFrame.angle_eq
    {w : FreeGroup (StandardLabels g)} {v : Fin 2 → FreeGroup (StandardLabels g)}
    {x : Fin (6 * g - 6) → ℝ} (F G : FixedWordFrame R hg e w v x)
    {n : MarkedRiemannSurface.{0, 0} R} (P : NormalizedCanonicalFuchsianModel hg e n)
    (hP : Unproved.Teichmuller.CanonicalLastPairAxisAlternation P)
    (hx : flattenFirstBookData P.firstBookCoordinates = x)
    {inc : OriginalFNCuffIncidence g} (D : OriginalFNRealization P.model inc) (j : Fin (3 * g - 3))
    (hS : realSLMobius (FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) w) ≠ 1)
    (htS : 4 < (Matrix.trace
      (FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) w).val) ^ 2)
    (hcov : Covers P.model.halfPlaneCover
      (FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) w) (D.cuff j).toLoop)
    (hfeet : ∀ s : Fin 2,
      let B := FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) (v s)
      ∃ (hB : realSLMobius B ≠ 1) (htB : 4 < (Matrix.trace B.val) ^ 2)
        (u z : ℍ) (N : HalfPlaneLine),
        P.model.halfPlaneCover u = (D.foot (j, s)).val ∧ u ≠ z ∧
        (hHyperbolicAxis _ hS htS).OrthogonalAt N u ∧
        (hHyperbolicAxis B hB htB).OrthogonalAt N z ∧
        hHyperbolicAxis _ hS htS ≠ hHyperbolicAxis B hB htB) : F.angle = G.angle := by
  let S := FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) w
  let B := fun s : Fin 2 => FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) (v s)
  choose hB htB u z N _hu _hne ho hbo hne using hfeet
  have hbo' (s : Fin 2) : (hHyperbolicAxis (B s) (hB s) (htB s)).Orthogonal (N s) :=
    ⟨z s, hbo s⟩
  obtain ⟨qF, hqF, hWF, hF⟩ := F.angle_eq_height P hP hx S B rfl (fun _ => rfl)
    hS htS hB htB u N ho hbo' hne
  obtain ⟨qG, hqG, hWG, hG⟩ := G.angle_eq_height P hP hx S B rfl (fun _ => rfl)
    hS htS hB htB u N ho hbo' hne
  let := n.surface.toRiemannAtlas.toChartedSpace
  obtain ⟨Γ, hΓ, hp⟩ := P.model.exists_halfPlaneCover_uniformization
  have hSΓ : S ∈ Γ := (hΓ S).mpr (canonicalWord_preserves_halfPlaneCover P w)
  have hLF := ((D.cuff j).full_period_of_raw_parameter_frame hp S F.E hSΓ hS htS hcov
    F.W qF F.p F.m hqF hWF F.hm F.hgap F.diag).1
  have hLG := ((D.cuff j).full_period_of_raw_parameter_frame hp S G.E hSΓ hS htS hcov
    G.W qG G.p G.m hqG hWG G.hm G.hgap G.diag).1
  have hheight := raw_positive_frames_log_height_difference S F.E G.E F.W G.W
    qF qG F.p F.m G.p G.m hqF hqG hWF hWG F.hm F.hgap G.hm G.hgap F.diag G.diag (u 0) (u 1)
  rw [hF, hG, hLF, hLG, hheight]

/-- The same fixed original main and neighboring words define a genuine
REAL analytic angular branch on the WHOLE Fricke image. Every actual
positive raw normalizer gives exactly that real value. -/
theorem OriginalFNRealization.exists_fixed_word_real_twist
    {M : HyperbolicSurfaceModel R.toRiemannSurface} {inc : OriginalFNCuffIncidence g}
    (D₀ : OriginalFNRealization M inc) (hgenus : R.HasGenus g)
    (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R hg e)
    (hAlt : ∀ n : MarkedRiemannSurface.{0, 0} R,
      Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA n))
    (j : Fin (3 * g - 3)) :
    ∃ (w : FreeGroup (StandardLabels g)) (v : Fin 2 → FreeGroup (StandardLabels g))
      (ψ : (Fin (6 * g - 6) → ℝ) → ℝ),
      AnalyticOnNhd ℝ ψ (nativeFrickeImage hA) ∧
      (∀ x : nativeFrickeImage hA,
        Circle.exp (ψ x) = originalFNGeometricPhase D₀ hg hgenus hA hAlt x j) ∧
      ∀ (n : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e n)
        (E : Matrix.SpecialLinearGroup (Fin 2) ℝ) (q p m : ℝ),
        q ≠ 0 → 0 < m → m < p →
        E⁻¹.val * (q • (FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) w).val) *
          E.val = !![p, 0; 0, m] →
        ψ (flattenFirstBookData P.firstBookCoordinates) =
          let C := fun s => E⁻¹.val *
            (FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) (v s)).val * E.val
          2 * Real.pi / Real.log (p / m) *
            (Real.log (Real.sqrt (-C 1 0 1 / C 1 1 0)) -
              Real.log (Real.sqrt (-C 0 0 1 / C 0 1 0))) := by
  classical
  obtain ⟨w, v, hgeometry⟩ := D₀.exists_fixed_selected_foot_words hg hgenus e j
  have hopen := (nativeFrickeImage_domain R hg hgenus hA hAlt).1
  have hframe (x : Fin (6 * g - 6) → ℝ) (hx : x ∈ nativeFrickeImage hA) :
      Nonempty (FixedWordFrame R hg e w v x) := by
    have hxkeep := hx
    obtain ⟨t, ht⟩ := hxkeep
    obtain ⟨n, rfl⟩ := Quotient.exists_rep t
    let P := chosenCanonicalModel hA n
    have hc : flattenFirstBookData P.firstBookCoordinates = x :=
      (finiteFrickeCoordinates_eq_model hA P).symm.trans ht
    obtain ⟨D, _tD, _hS, htS, _hcov, _hfeet⟩ := hgeometry n P
    obtain ⟨ε, W, E, hε, _hW, _hE, _hC, _hL, hnear⟩ :=
      exists_canonicalLocal_analytic_all_word_parameters P (hAlt n) w htS
    have hn := hnear.self_of_nhds
    refine ⟨⟨ε • W x w, fun s => W x (v s), E x,
      rawHyperbolicEigenPlus (ε • W x w), rawHyperbolicEigenMinus (ε • W x w),
      ?_, ?_, ?_, ?_⟩⟩
    · simpa only [hc] using hn.1
    · simpa only [hc] using hn.2.1
    · simpa only [hc] using hn.2.2.1
    · intro k Q hQ hQc
      have hraw := hn.2.2.2 k Q hQ (hQc.trans hc.symm)
      obtain ⟨q, hq, hW⟩ := hraw w
      choose r hr hV using fun s => hraw (v s)
      refine ⟨ε * q, r, mul_ne_zero ?_ hq, hr, ?_, ?_⟩
      · rcases hε with rfl | rfl <;> norm_num
      · simpa only [hc, smul_smul] using congrArg (fun V => ε • V) hW
      · intro s; simpa only [hc] using hV s
  let frame := fun x hx => Classical.choice (hframe x hx)
  let ψ := fun x => if hx : x ∈ nativeFrickeImage hA then (frame x hx).angle else 0
  have hψ (x : Fin (6 * g - 6) → ℝ) (hx : x ∈ nativeFrickeImage hA)
      (F : FixedWordFrame R hg e w v x) : ψ x = F.angle := by
    have hxkeep := hx
    obtain ⟨t, ht⟩ := hxkeep
    obtain ⟨n, rfl⟩ := Quotient.exists_rep t
    let P := chosenCanonicalModel hA n
    have hc : flattenFirstBookData P.firstBookCoordinates = x :=
      (finiteFrickeCoordinates_eq_model hA P).symm.trans ht
    obtain ⟨D, _tD, hS, htS, hcov, hfeet⟩ := hgeometry n P
    exact (dite_eq_left hx).trans ((frame x hx).angle_eq F P (hAlt n) hc D j hS htS hcov hfeet)
  have hlocal (n : MarkedRiemannSurface.{0, 0} R) (P : NormalizedCanonicalFuchsianModel hg e n)
      (hP : Unproved.Teichmuller.CanonicalLastPairAxisAlternation P)
      (htS : 4 < (Matrix.trace
        (FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) w).val) ^ 2) :=
    exists_canonicalLocal_analytic_all_word_parameters P hP w htS
  refine ⟨w, v, ψ, ?_, ?_, ?_⟩
  · intro x hx
    have hxkeep := hx
    obtain ⟨t, ht⟩ := hxkeep
    obtain ⟨n, rfl⟩ := Quotient.exists_rep t
    let P := chosenCanonicalModel hA n
    let a := flattenFirstBookData P.firstBookCoordinates
    have ha : a = x := (finiteFrickeCoordinates_eq_model hA P).symm.trans ht
    obtain ⟨D, _tD, _hS, htS, _hcov, _hfeet⟩ := hgeometry n P
    obtain ⟨ε, W, E, hε, _hW, _hE, hC, hL, hnear⟩ := hlocal n P (hAlt n) htS
    let L := fun y => rawHyperbolicLogPeriod (ε • W y w)
    let C := fun s y => (E y)⁻¹.val * W y (v s) * (E y).val
    let y := fun s x => Real.sqrt (-C s x 0 1 / C s x 1 0)
    let f := fun x => 2 * Real.pi / L x * (Real.log (y 1 x) - Real.log (y 0 x))
    have hdata (z : Fin (6 * g - 6) → ℝ) (hz : z ∈ nativeFrickeImage hA)
        (hn : 0 < rawHyperbolicEigenMinus (ε • W z w) ∧
          rawHyperbolicEigenMinus (ε • W z w) < rawHyperbolicEigenPlus (ε • W z w) ∧
          (E z)⁻¹.val * (ε • W z w) * (E z).val =
            !![rawHyperbolicEigenPlus (ε • W z w), 0; 0, rawHyperbolicEigenMinus (ε • W z w)] ∧
          ∀ (k : MarkedRiemannSurface.{0, 0} R) (Q : NormalizedCanonicalFuchsianModel hg e k),
            Unproved.Teichmuller.CanonicalLastPairAxisAlternation Q →
            flattenFirstBookData Q.firstBookCoordinates = z →
            ∀ u : FreeGroup (StandardLabels g), ∃ r : ℝ, r ≠ 0 ∧ W z u = r •
              (FreeGroup.lift (fun s => Q.matrices ((edgeLabelEquiv g).symm s)) u).val) :
        ψ z = f z ∧ 0 < L z ∧
          ∀ s, C s z 1 0 ≠ 0 ∧ 0 < -C s z 0 1 / C s z 1 0 := by
      let F : FixedWordFrame R hg e w v z :=
        ⟨ε • W z w, fun s => W z (v s), E z,
          rawHyperbolicEigenPlus (ε • W z w), rawHyperbolicEigenMinus (ε • W z w),
          hn.1, hn.2.1, hn.2.2.1, by
            intro k Q hQ hc
            obtain ⟨q, hq, hraw⟩ := hn.2.2.2 k Q hQ hc w
            choose r hr hv using fun s => hn.2.2.2 k Q hQ hc (v s)
            refine ⟨ε * q, r, mul_ne_zero ?_ hq, hr, ?_, hv⟩
            · rcases hε with rfl | rfl <;> norm_num
            · rw [hraw, smul_smul]⟩
      have hval : ψ z = f z := hψ z hz F
      obtain ⟨t, ht⟩ := hz
      obtain ⟨k, rfl⟩ := Quotient.exists_rep t
      let Q := chosenCanonicalModel hA k
      have hc : flattenFirstBookData Q.firstBookCoordinates = z :=
        (finiteFrickeCoordinates_eq_model hA Q).symm.trans ht
      obtain ⟨D, _tD, hS, htS, hcov, hfeet⟩ := hgeometry k Q
      let S := FreeGroup.lift (fun s => Q.matrices ((edgeLabelEquiv g).symm s)) w
      let B := fun s : Fin 2 => FreeGroup.lift (fun i => Q.matrices ((edgeLabelEquiv g).symm i)) (v s)
      choose hB htB u r N _hu _hne ho hbo hne using hfeet
      obtain ⟨q, r, hq, hr, hW, hV⟩ := F.word_eq k Q (hAlt k) hc
      have hheight (s : Fin 2) := raw_parameter_commonFoot_height S (B s) (E z) hS htS
        (hB s) (htB s) (u s) (N s) (ho s) ⟨_, hbo s⟩ (hne s)
        F.W (F.V s) q (r s) F.p F.m hq hW (hr s) (hV s) F.hm F.hgap F.diag
      exact ⟨hval, Real.log_pos ((one_lt_div hn.1).mpr hn.2.1),
        fun s => ⟨(hheight s).1, (hheight s).2.1⟩⟩
    have haI : a ∈ nativeFrickeImage hA := ha.symm ▸ hx
    have hbase := hdata a haI hnear.self_of_nhds
    have hy (s : Fin 2) : AnalyticAt ℝ (y s) a := by
      have hr : AnalyticAt ℝ (fun x => -C s x 0 1 / C s x 1 0) a :=
        (hC (v s) 0 1).neg.div (hC (v s) 1 0) (hbase.2.2 s).1
      exact (hr.contDiffAt.sqrt (hbase.2.2 s).2.ne').analyticAt
    have hylog (s : Fin 2) : AnalyticAt ℝ (fun x => Real.log (y s x)) a := by
      have hl : AnalyticAt ℝ Real.log (y s a) :=
        analyticAt_log (Real.sqrt_pos.mpr (hbase.2.2 s).2)
      exact hl.comp (f := y s) (hy s)
    have hf : AnalyticAt ℝ f a := by
      simpa only [Pi.sub_def, Pi.mul_def, Pi.div_def] using
        (analyticAt_const.div hL hbase.2.1.ne').mul ((hylog 1).sub (hylog 0))
    rw [← ha]
    apply hf.congr
    filter_upwards [hnear, hopen.mem_nhds haI] with z hn hz
    exact (hdata z hz hn).1.symm
  · intro x
    obtain ⟨t, ht⟩ := x.property
    obtain ⟨n, rfl⟩ := Quotient.exists_rep t
    let P := chosenCanonicalModel hA n
    have hc : flattenFirstBookData P.firstBookCoordinates = x.val :=
      (finiteFrickeCoordinates_eq_model hA P).symm.trans ht
    let F := frame x.val x.property
    obtain ⟨D, tD, hS, htS, hcov, hfeet⟩ := hgeometry n P
    let S := FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) w
    let B := fun s : Fin 2 => FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) (v s)
    choose hB htB u z N hu _hne ho hbo hne using hfeet
    obtain ⟨q, r, hq, hr, hW, hV⟩ := F.word_eq n P (hAlt n) hc
    let := n.surface.toRiemannAtlas.toChartedSpace
    obtain ⟨Γ, hΓ, hp⟩ := P.model.exists_halfPlaneCover_uniformization
    have hSΓ : S ∈ Γ := (hΓ S).mpr (canonicalWord_preserves_halfPlaneCover P w)
    have hphase := (original_cuff_phase_eq_raw_neighbor_formula (D.cuff j) (D.simple j) hp S F.E
      hSΓ hS htS hcov B hB htB (fun s => D.foot (j, s)) u N hu ho
      (fun s => ⟨z s, hbo s⟩) hne F.W F.V q r F.p F.m hq hW hr hV F.hm F.hgap F.diag).2.2
    have hgeometric := originalFNGeometricPhase_coordinates D₀ hg hgenus hA hAlt n P.model D tD j
    have hfinite : finiteFrickeCoordinates hA (TeichmullerSpace.mk n) = x.val := ht
    have hgeo : originalFNGeometricPhase D₀ hg hgenus hA hAlt x j = D.phase j := by
      simpa only [hfinite] using hgeometric
    exact (congrArg Circle.exp (hψ x.val x.property F)).trans (hphase.symm.trans hgeo.symm)
  · intro n P E q p m hq hm hgap hdiag
    let x := flattenFirstBookData P.firstBookCoordinates
    have hx : x ∈ nativeFrickeImage hA :=
      ⟨TeichmullerSpace.mk n, finiteFrickeCoordinates_eq_model hA P⟩
    let F := frame x hx
    obtain ⟨D, _tD, hS, htS, hcov, hfeet⟩ := hgeometry n P
    let S := FreeGroup.lift (fun s => P.matrices ((edgeLabelEquiv g).symm s)) w
    let B := fun s : Fin 2 => FreeGroup.lift (fun z => P.matrices ((edgeLabelEquiv g).symm z)) (v s)
    choose hB htB u z N _hu _hne ho hbo hne using hfeet
    -- The frame matching is valid at every actual canonical model with
    -- these coordinates, irrespective of its chosen representative.
    have hP : Unproved.Teichmuller.CanonicalLastPairAxisAlternation P := by
      exact P.canonicalLastPairAxisAlternation
    obtain ⟨qF, hqF, hWF, hF⟩ := F.angle_eq_height P hP rfl S B rfl (fun _ => rfl)
      hS htS hB htB u N ho (fun s => ⟨z s, hbo s⟩) hne
    have hh (s : Fin 2) := raw_parameter_commonFoot_height S (B s) E hS htS (hB s) (htB s)
      (u s) (N s) (ho s) ⟨z s, hbo s⟩ (hne s) (q • S.val) (B s).val q 1 p m
      hq rfl one_ne_zero (by simp) hm hgap hdiag
    have hheight := raw_positive_frames_log_height_difference S F.E E F.W (q • S.val)
      qF q F.p F.m p m hqF hq hWF rfl F.hm F.hgap hm hgap F.diag hdiag (u 0) (u 1)
    let := n.surface.toRiemannAtlas.toChartedSpace
    obtain ⟨Γ, hΓ, hp⟩ := P.model.exists_halfPlaneCover_uniformization
    have hSΓ : S ∈ Γ := (hΓ S).mpr (canonicalWord_preserves_halfPlaneCover P w)
    have hLF := ((D.cuff j).full_period_of_raw_parameter_frame hp S F.E hSΓ hS htS hcov
      F.W qF F.p F.m hqF hWF F.hm F.hgap F.diag).1
    have hLG := ((D.cuff j).full_period_of_raw_parameter_frame hp S E hSΓ hS htS hcov
      (q • S.val) q p m hq rfl hm hgap hdiag).1
    rw [hψ x hx F, hF, hLF, ← hLG, ← hheight, (hh 0).2.2, (hh 1).2.2]

end LowDimensionalTopology.Geometry.Teichmuller
