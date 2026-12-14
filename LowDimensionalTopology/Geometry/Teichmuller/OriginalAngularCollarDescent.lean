/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularSignedFootClocks
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularHalfCollarConformal
public import LowDimensionalTopology.External.PaperLib.Topology.Homeomorph.Gluing

/-! Descend the actual elementary half-collar corrections through the
unchanged original full-period covering. The entire projected canonical
collar has its genuine quotient topology, and the descended maps retain
the prescribed matrix, frame, full period and intrinsic side labels. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane

namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)

set_option backward.isDefEq.respectTransparency false in
/-- The exact full-period cyclic fibers in the given positive normalized
canonical strip. No generator or normalization is replaced. -/
theorem originalCuff_normalized_canonical_fibers
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (_hs : 0 < s) (hA : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s)) :
    ∀ z ∈ hCanonicalRegion (hLogDilationSL s),
      ∀ w ∈ hCanonicalRegion (hLogDilationSL s),
        LiZhongQC.adjustProjection M.halfPlaneCover Q z =
            LiZhongQC.adjustProjection M.halfPlaneCover Q w ↔
          ∃ n : ℤ, w = hLogDilationSL ((n : ℝ) * s) • z := by
  let := R.toRiemannAtlas.toChartedSpace
  have hfib := originalCuff_canonical_fibers_of_covers q hq hp A hA hcov
  have hcan (z : ℍ) (hz : z ∈ hCanonicalRegion (hLogDilationSL s)) :
      Q⁻¹ • z ∈ hCanonicalRegion A := by
    rw [← hCanonicalRegion_congr _ _ hQA] at hz
    apply (hCanonicalRegion_conjugation_mem A Q (Q⁻¹ • z)).mp
    simpa only [smul_inv_smul] using hz
  have hpower (n : ℤ) (z : ℍ) :
      Q • (A ^ n • (Q⁻¹ • z)) = hLogDilationSL ((n : ℝ) * s) • z := by
    have hn : realSLMobius (Q * A ^ n * Q⁻¹) =
        realSLMobius (hLogDilationSL ((n : ℝ) * s)) := by
      rw [← hLogDilationSL_zpow, map_zpow, ← hQA]
      simp only [map_mul, map_inv, map_zpow]
      simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using
        ((MulAut.conj (realSLMobius Q)).toMonoidHom.map_zpow (realSLMobius A) n)
    have hh := congrArg (fun E : ℍ ≃ᵢ ℍ => E z) (hSLIsometry_eq_of_realSLMobius_eq _ _ hn)
    change (Q * A ^ n * Q⁻¹) • z = hLogDilationSL ((n : ℝ) * s) • z at hh
    simpa only [mul_smul] using hh
  intro z hz w hw
  change M.halfPlaneCover (Q⁻¹ • z) = M.halfPlaneCover (Q⁻¹ • w) ↔ _
  rw [hfib _ (hcan z hz) _ (hcan w hw)]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, (smul_inv_smul Q w).symm.trans ((congrArg (Q • ·) hn).trans (hpower n z))⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, (MulAction.injective Q) ?_⟩
    change Q • (Q⁻¹ • w) = Q • (A ^ n • (Q⁻¹ • z))
    rw [smul_inv_smul, hpower, hn]

set_option backward.isDefEq.respectTransparency false in
/-- The actual canonical strip, as a subtype, with its actual elementary
correction. Both full half-plane homeomorphisms preserve the strip. -/
def bookAngularCanonicalStripHomeomorph (θ : Width) (t s : ℝ) (left c : Fin 2) :
    hCanonicalRegion (hLogDilationSL s) ≃ₜ hCanonicalRegion (hLogDilationSL s) := by
  let F := bookAngularHalfCollarCorrection θ t left c
  have hF (z : ℍ) : F z ∈ hCanonicalRegion (hLogDilationSL s) ↔
      z ∈ hCanonicalRegion (hLogDilationSL s) := by
    classical
    by_cases h : c = left
    · simp only [F, bookAngularHalfCollarCorrection, ite_eq_left h]
      change elementaryMap θ (-t) (verticalDilationSL (Real.exp (-t)) (Real.exp_pos _) • z) ∈
        hCanonicalRegion (hLogDilationSL s) ↔ z ∈ hCanonicalRegion (hLogDilationSL s)
      rw [elementaryMap_mem_canonical_strip_iff]
      have he : verticalDilationSL (Real.exp (-t)) (Real.exp_pos _) • z =
          (⟨Real.exp (-t), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • z := by
        apply UpperHalfPlane.ext
        rw [verticalDilationSL_coe, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
      rw [he]
      exact positive_radial_mem_canonical_strip_iff _ _ _
    · simp only [F, bookAngularHalfCollarCorrection, ite_eq_right h]
      change elementaryMap θ (-t) z ∈ hCanonicalRegion (hLogDilationSL s) ↔
        z ∈ hCanonicalRegion (hLogDilationSL s)
      exact elementaryMap_mem_canonical_strip_iff _ _ _ _
  exact F.subtype (fun z => (hF z).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Each prescribed half-collar correction commutes with the SAME full
positive dilation powers, which is the actual descent compatibility. -/
theorem bookAngularHalfCollarCorrection_dilation
    (θ : Width) (t s : ℝ) (left c : Fin 2) (z : ℍ) :
    bookAngularHalfCollarCorrection θ t left c (hLogDilationSL s • z) =
      hLogDilationSL s • bookAngularHalfCollarCorrection θ t left c z := by
  have he (w : ℍ) : hLogDilationSL s • w =
      (⟨Real.exp (2 * s), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • w := by
    apply UpperHalfPlane.ext
    rw [hLogDilationSL_coe, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
  classical
  by_cases h : c = left
  · simp only [bookAngularHalfCollarCorrection, ite_eq_left h, leftAngularHalfCollarCorrection,
      Homeomorph.trans_apply, Homeomorph.smul_apply, elementaryAngularHomeomorph]
    have hc (w : ℍ) : verticalDilationSL (Real.exp (-t)) (Real.exp_pos _) •
        (hLogDilationSL s • w) = hLogDilationSL s •
          (verticalDilationSL (Real.exp (-t)) (Real.exp_pos _) • w) := by
      apply UpperHalfPlane.ext
      rw [verticalDilationSL_coe, hLogDilationSL_coe, hLogDilationSL_coe, verticalDilationSL_coe]
      ring
    change elementaryMap θ (-t) (verticalDilationSL (Real.exp (-t)) (Real.exp_pos _) •
      (hLogDilationSL s • z)) = hLogDilationSL s •
        elementaryMap θ (-t) (verticalDilationSL (Real.exp (-t)) (Real.exp_pos _) • z)
    rw [hc, he, elementaryMap_pos_real_smul, ← he]
  · simp only [bookAngularHalfCollarCorrection, ite_eq_right h, rightAngularHalfCollarCorrection,
      elementaryAngularHomeomorph]
    change elementaryMap θ (-t) (hLogDilationSL s • z) =
      hLogDilationSL s • elementaryMap θ (-t) z
    rw [he, elementaryMap_pos_real_smul, ← he]

set_option backward.isDefEq.respectTransparency false in
/-- Descent through a genuine quotient map with the exact fiber relation.
This is the standard kernel-quotient homeomorphism construction. -/
theorem exists_homeomorph_of_quotient_self_fiber
    {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
    (p : C(S, Y)) (hp : IsQuotientMap p) (F : S ≃ₜ S)
    (hfib : ∀ u v, p u = p v ↔ p (F u) = p (F v)) :
    ∃ H : Y ≃ₜ Y, ∀ u, H (p u) = p (F u) := by
  let pF : C(S, Y) := p.comp (ContinuousMap.ofClass F)
  have hpF : IsQuotientMap pF := hp.comp F.isQuotientMap
  let E : Quotient (Setoid.ker p) ≃ₜ Quotient (Setoid.ker pF) :=
    Homeomorph.Quotient.congrRight hfib
  let H := hp.homeomorph.symm.trans (E.trans hpF.homeomorph)
  refine ⟨H, fun u => ?_⟩
  change hpF.homeomorph (E (hp.homeomorph.symm (p u))) = pF u
  rw [← show hp.homeomorph (Quotient.mk _ u) = p u from rfl, hp.homeomorph.symm_apply_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual source collar has a descended elementary correction,
with the literal original covering square and copy label preserved. -/
theorem originalCuff_exists_canonical_collar_correction
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    {Γ : Subgroup Deck}
    (hp : let := R.toRiemannAtlas.toChartedSpace;
      LiZhongQC.IsUniformization Γ M.halfPlaneCover)
    (A Q : Deck) (s : ℝ) (hs : 0 < s) (hA : A ∈ Γ)
    (hcov : LiZhongQC.Covers M.halfPlaneCover A q.toLoop)
    (hQA : realSLMobius (Q * A * Q⁻¹) = realSLMobius (hLogDilationSL s))
    (t : ℝ) (left c : Fin 2) :
    let S := hCanonicalRegion (hLogDilationSL s)
    let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
    ∃ H : (pQ '' S) ≃ₜ (pQ '' S),
      ∀ z : S, (H ⟨pQ z, z, z.property, rfl⟩).val =
        pQ (bookAngularHalfCollarCorrection (canonicalBandWidth s hs) t left c z) := by
  let := R.toRiemannAtlas.toChartedSpace
  let S := hCanonicalRegion (hLogDilationSL s)
  let pQ := LiZhongQC.adjustProjection M.halfPlaneCover Q
  let θ := canonicalBandWidth s hs
  let F := bookAngularCanonicalStripHomeomorph θ t s left c
  let p : C(S, pQ '' S) :=
    ⟨fun z => ⟨pQ z, z, z.property, rfl⟩,
      (((LiZhongQC.adjustProjection_isUniformization hp Q).1.continuous).comp
        continuous_subtype_val).subtype_mk _⟩
  have hSo : IsOpen S := by
    change IsOpen (hCanonicalRegion (hLogDilationSL s))
    rw [hCanonicalRegion_logDilation]
    exact isOpen_lt ((continuous_const.mul UpperHalfPlane.continuous_re).abs)
      UpperHalfPlane.continuous_im
  have hpq : IsQuotientMap p := by
    apply IsOpenQuotientMap.isQuotientMap
    refine ⟨?_, p.continuous, ?_⟩
    · rintro ⟨_, z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
    · exact (((LiZhongQC.adjustProjection_isUniformization hp Q).1.isLocalHomeomorph.isOpenMap).domRestrict
        hSo).codRestrict _
  have hiff (u v : S) : p u = p v ↔ p (F u) = p (F v) := by
    have hcyc := originalCuff_normalized_canonical_fibers q hq hp A Q s hs hA hcov hQA
    have hrel (u v : S) : p u = p v ↔ ∃ n : ℤ, v.val = hLogDilationSL ((n : ℝ) * s) • u.val := by
      rw [Subtype.mk_eq_mk]
      exact hcyc u u.property v v.property
    rw [hrel, hrel]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      change bookAngularHalfCollarCorrection θ t left c v.val = _
      rw [hn, bookAngularHalfCollarCorrection_dilation]
      rfl
    · rintro ⟨n, hn⟩
      refine ⟨n, (bookAngularHalfCollarCorrection θ t left c).injective ?_⟩
      change bookAngularHalfCollarCorrection θ t left c v.val = _ at hn
      rw [bookAngularHalfCollarCorrection_dilation]
      exact hn
  obtain ⟨H, hH⟩ := exists_homeomorph_of_quotient_self_fiber p hpq F hiff
  exact ⟨H, fun z => congrArg Subtype.val (hH z)⟩

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
