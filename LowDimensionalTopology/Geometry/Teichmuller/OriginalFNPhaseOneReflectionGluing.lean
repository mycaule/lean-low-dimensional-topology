/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNIntrinsicReflection
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNReferenceReflectionGluing
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNProjectedCuffPhase
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularCuffReflectionFixedPoints

/-! Compatibility of the actual intrinsic pants reflections at phase one.
The two incident copies remain separate, including a self-glued pair. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Hyperbolic

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {M : HyperbolicSurfaceModel R.toRiemannSurface} {g : ℕ}
  {inc : OriginalFNCuffIncidence g}

/-- The actual intrinsic copy projection has one common phase sign on
the prescribed global cuff, with the literal incidence label recovered. -/
theorem OriginalFNRealization.copyCuffProjection_phase_eq_or_inv
    (D : OriginalFNRealization M inc) (s : Fin (3 * g - 3) × Fin 2) :
    (∀ a b : range ((D.pants (inc.copy s).1).cuff (inc.copy s).2).curve,
      originalCuffTwistPhase (D.cuff s.1) (D.simple s.1)
        (D.copyCuffProjectionHomeomorph s a) (D.copyCuffProjectionHomeomorph s b) =
          originalCuffTwistPhase ((D.pants (inc.copy s).1).cuff (inc.copy s).2)
            ((D.pants (inc.copy s).1).simple (inc.copy s).2) a b) ∨
    (∀ a b : range ((D.pants (inc.copy s).1).cuff (inc.copy s).2).curve,
      originalCuffTwistPhase (D.cuff s.1) (D.simple s.1)
        (D.copyCuffProjectionHomeomorph s a) (D.copyCuffProjectionHomeomorph s b) =
          (originalCuffTwistPhase ((D.pants (inc.copy s).1).cuff (inc.copy s).2)
            ((D.pants (inc.copy s).1).simple (inc.copy s).2) a b)⁻¹) := by
  let P := D.pants (inc.copy s).1
  let i := (inc.copy s).2
  let j := (inc.copy.symm ((inc.copy s).1, i)).1
  have hj : j = s.1 := congrArg Prod.fst (inc.copy.symm_apply_apply s)
  have hcurve (t : ℝ) : (D.cuff s.1).curve t = (D.cuff j).curve t :=
    congrArg (fun k => (D.cuff k).curve t) hj.symm
  have hphase := (originalCuffTwistPhase_of_covering_isometry
    (D.cuff j) (D.cuff s.1) (D.simple j) (D.simple s.1)
    id (IsometryEquiv.refl ℍ) (fun _ => rfl) hcurve).2
  have hfoot (a : range (P.cuff i).curve) :
      originalCuffMappedFoot (D.cuff j) (D.cuff s.1) id hcurve (P.cuffMap i a) =
        D.copyCuffProjectionHomeomorph s a := Subtype.ext rfl
  rcases P.cuffMap_phase_eq_or_inv i (D.simple j) with hp | hp
  · left
    intro a b
    have hh := hphase (P.cuffMap i a) (P.cuffMap i b)
    rw [hfoot a, hfoot b] at hh
    exact hh.trans (hp a b)
  · right
    intro a b
    have hh := hphase (P.cuffMap i a) (P.cuffMap i b)
    rw [hfoot a, hfoot b] at hh
    exact hh.trans (hp a b)

private theorem cuff_phase_inverting_maps_eq
    (q : OriginalClosedGeodesic M)
    (hq : Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X))
    (J K : range q.curve → range q.curve)
    (hJ : ∀ a b, originalCuffTwistPhase q hq (J a) (J b) =
      (originalCuffTwistPhase q hq a b)⁻¹)
    (hK : ∀ a b, originalCuffTwistPhase q hq (K a) (K b) =
      (originalCuffTwistPhase q hq a b)⁻¹)
    (a b : range q.curve) (hJa : J a = a) (hKb : K b = b)
    (hphase : originalCuffTwistPhase q hq a b = 1) : J = K := by
  have hba : b = a := originalCuffTwistPhase_injective_right q hq a
    (hphase.trans (originalCuffTwistPhase_self q hq a).symm)
  subst b
  funext z
  apply originalCuffTwistPhase_injective_right q hq a
  calc
    originalCuffTwistPhase q hq a (J z) = originalCuffTwistPhase q hq (J a) (J z) := by rw [hJa]
    _ = (originalCuffTwistPhase q hq a z)⁻¹ := hJ a z
    _ = originalCuffTwistPhase q hq (K a) (K z) := (hK a z).symm
    _ = originalCuffTwistPhase q hq a (K z) := by rw [hKb]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- At phase one the independently constructed actual pants reflections
agree on each paired original cuff and descend to one genuine involution.
Every original cuff and every original pants component is retained. -/
theorem OriginalFNRealization.exists_phase_one_reflection_homeomorph
    (D : OriginalFNRealization M inc) (hphaseOne : ∀ j, D.phase j = 1) :
    ∃ (J : X ≃ₜ X) (Jp : ∀ a, (D.pants a).Extension ≃ₜ (D.pants a).Extension),
      Function.Involutive J ∧
      (∀ j, J '' range (D.cuff j).curve = range (D.cuff j).curve) ∧
      (∀ a, J '' (D.component a).val = (D.component a).val) ∧
      (∀ a, RiemannAntianalyticMap (D.pants a).riemannSurface.toRiemannAtlas
        (D.pants a).riemannSurface.toRiemannAtlas (Jp a)) ∧
      (∀ a, Jp a '' (D.pants a).kernel = (D.pants a).kernel) ∧
      ∀ a (z : closure (D.pants a).kernel),
        J ((D.pants a).projection z.val) = (D.pants a).projection (Jp a z.val) := by
  classical
  let (a : Fin (2 * g - 2)) : T2Space (D.pants a).Extension := (D.pants a).riemannSurface.t2Space
  have hex (a : Fin (2 * g - 2)) := (D.pants a).exists_whole_reflection_and_phase
  choose Jp ι hanti hinv hcover hK hcl hcuff hphase using hex
  let E (a : Fin (2 * g - 2)) : closure (D.pants a).kernel ≃ₜ closure (D.pants a).kernel :=
    ((Jp a).image (closure (D.pants a).kernel)).trans (Homeomorph.setCongr (hcl a))
  let K (s : Fin (3 * g - 3) × Fin 2) :=
    originalPantsCuffTraceHomeomorph (D.pants (inc.copy s).1).kernel
      ((D.pants (inc.copy s).1).cuff (inc.copy s).2) (D.reference_cuff_trace _ _)
  let C (s : Fin (3 * g - 3) × Fin 2) := D.copyCuffProjectionHomeomorph s
  let W (s : Fin (3 * g - 3) × Fin 2) :=
    ((Jp (inc.copy s).1).image (range ((D.pants (inc.copy s).1).cuff (inc.copy s).2).curve)).trans
      (Homeomorph.setCongr (hcuff (inc.copy s).1 (inc.copy s).2))
  let b (s : Fin (3 * g - 3) × Fin 2) := (K s).trans ((W s).trans (K s).symm)
  let r (s : Fin (3 * g - 3) × Fin 2) := (C s).symm.trans ((W s).trans (C s))
  let P (s : Fin (3 * g - 3) × Fin 2) := (K s).trans (C s)
  have hrphase (s : Fin (3 * g - 3) × Fin 2) :
      ∀ a b, originalCuffTwistPhase (D.cuff s.1) (D.simple s.1) (r s a) (r s b) =
        (originalCuffTwistPhase (D.cuff s.1) (D.simple s.1) a b)⁻¹ := by
    have hcompare :
        (∀ a b, originalCuffTwistPhase (D.cuff s.1) (D.simple s.1) a b =
          originalCuffTwistPhase ((D.pants (inc.copy s).1).cuff (inc.copy s).2)
            ((D.pants (inc.copy s).1).simple (inc.copy s).2) ((C s).symm a) ((C s).symm b)) ∨
        (∀ a b, originalCuffTwistPhase (D.cuff s.1) (D.simple s.1) a b =
          (originalCuffTwistPhase ((D.pants (inc.copy s).1).cuff (inc.copy s).2)
            ((D.pants (inc.copy s).1).simple (inc.copy s).2) ((C s).symm a) ((C s).symm b))⁻¹) := by
      rcases D.copyCuffProjection_phase_eq_or_inv s with h | h
      · left
        intro a b
        have hh := h ((C s).symm a) ((C s).symm b)
        change originalCuffTwistPhase (D.cuff s.1) (D.simple s.1)
          (C s ((C s).symm a)) (C s ((C s).symm b)) = _ at hh
        simpa only [(C s).apply_symm_apply] using hh
      · right
        intro a b
        have hh := h ((C s).symm a) ((C s).symm b)
        change originalCuffTwistPhase (D.cuff s.1) (D.simple s.1)
          (C s ((C s).symm a)) (C s ((C s).symm b)) = _ at hh
        simpa only [(C s).apply_symm_apply] using hh
    apply circlePhase_inversion_of_signed_comparison
      (originalCuffTwistPhase (D.cuff s.1) (D.simple s.1))
      (originalCuffTwistPhase ((D.pants (inc.copy s).1).cuff (inc.copy s).2)
        ((D.pants (inc.copy s).1).simple (inc.copy s).2)) (C s).symm (r s) (W s) hcompare
    · intro a
      change (C s).symm (C s (W s ((C s).symm a))) = W s ((C s).symm a)
      exact (C s).symm_apply_apply _
    · exact hphase (inc.copy s).1 (inc.copy s).2
  have hrfix (s : Fin (3 * g - 3) × Fin 2) : r s (D.foot s) = D.foot s := by
    let c : range ((D.pants (inc.copy s).1).cuff (inc.copy s).2).curve :=
      ⟨(D.seam s).curve 0, D.seam_start s⟩
    have hfoot : C s c = D.foot s := Subtype.ext (D.copyCuffProjectionHomeomorph_val s c)
    have hfix : W s c = c := by
      apply Subtype.ext
      exact ((D.pants (inc.copy s).1).whole_isometry_fixes_shortest_seam_endpoints
        (Jp (inc.copy s).1) (ι (inc.copy s).1) (hcover (inc.copy s).1) (hK (inc.copy s).1)
        (hcuff (inc.copy s).1) (inc.copy s).2 (inc.other s) (inc.other_ne s).symm
        (D.seam s) (D.seam_start s) (D.seam_end s) (D.seam_minimal s)).1
    rw [← hfoot]
    change C s (W s ((C s).symm (C s c))) = C s c
    rw [(C s).symm_apply_apply, hfix]
  have hreq (j : Fin (3 * g - 3)) : r (j, 0) = r (j, 1) := by
    have hh := cuff_phase_inverting_maps_eq (D.cuff j) (D.simple j)
      (r (j, 0)) (r (j, 1)) (hrphase (j, 0)) (hrphase (j, 1))
      (D.foot (j, 0)) (D.foot (j, 1)) (hrfix (j, 0)) (hrfix (j, 1)) (hphaseOne j)
    apply Homeomorph.ext
    intro z
    exact congrFun hh z
  have hEb (s : Fin (3 * g - 3) × Fin 2)
      (z : range (D.referenceCuffParameter (inc.copy s).1 (inc.copy s).2)) :
      E (inc.copy s).1 z.val = (b s z).val := by
    apply Subtype.ext
    have hh := congrArg Subtype.val ((K s).apply_symm_apply (W s (K s z)))
    change ((K s).symm (W s (K s z))).val.val = Jp (inc.copy s).1 z.val.val at hh
    exact hh.symm
  have hPb (s : Fin (3 * g - 3) × Fin 2)
      (z : range (D.referenceCuffParameter (inc.copy s).1 (inc.copy s).2)) :
      P s (b s z) = r s (P s z) := by
    change C s (K s ((K s).symm (W s (K s z)))) =
      C s (W s ((C s).symm (C s (K s z))))
    rw [(K s).apply_symm_apply, (C s).symm_apply_apply]
  have hPpair (j : Fin (3 * g - 3))
      (z : range (D.referenceCuffParameter (inc.copy (j, 0)).1 (inc.copy (j, 0)).2)) :
      P (j, 1) (D.referenceCoreBoundaryMap j z) = P (j, 0) z := by
    change C (j, 1) (K (j, 1) ((K (j, 1)).symm
      (D.referenceCuffBoundaryMap j (K (j, 0) z)))) = C (j, 0) (K (j, 0) z)
    rw [(K (j, 1)).apply_symm_apply]
    change C (j, 1) ((C (j, 1)).symm (C (j, 0) (K (j, 0) z))) = _
    rw [(C (j, 1)).apply_symm_apply]
  have hpair (j : Fin (3 * g - 3))
      (z : range (D.referenceCuffParameter (inc.copy (j, 0)).1 (inc.copy (j, 0)).2)) :
      b (j, 1) (D.referenceCoreBoundaryMap j z) = D.referenceCoreBoundaryMap j (b (j, 0) z) := by
    apply (P (j, 1)).injective
    calc
      P (j, 1) (b (j, 1) (D.referenceCoreBoundaryMap j z)) =
          r (j, 1) (P (j, 1) (D.referenceCoreBoundaryMap j z)) :=
        hPb (j, 1) (D.referenceCoreBoundaryMap j z)
      _ = r (j, 1) (P (j, 0) z) := congrArg (r (j, 1)) (hPpair j z)
      _ = r (j, 0) (P (j, 0) z) :=
        congrArg (fun H : range (D.cuff j).curve ≃ₜ range (D.cuff j).curve => H (P (j, 0) z))
          (hreq j).symm
      _ = P (j, 0) (b (j, 0) z) := (hPb (j, 0) z).symm
      _ = P (j, 1) (D.referenceCoreBoundaryMap j (b (j, 0) z)) := (hPpair j (b (j, 0) z)).symm
  let J := D.referenceClosedPantsHomeomorph E b hEb hpair
  have hproj (a : Fin (2 * g - 2)) (z : closure (D.pants a).kernel) :
      J ((D.pants a).projection z.val) = (D.pants a).projection (Jp a z.val) :=
    D.referenceClosedPantsHomeomorph_projection E b hEb hpair a z
  have hJi : Function.Involutive J := by
    intro x
    obtain ⟨q, hqx⟩ := D.referenceFinitePantsReconstructionHomeomorph.surjective x
    obtain ⟨⟨a, z⟩, rfl⟩ := Quotient.exists_rep q
    have hx : (D.pants a).projection z.val = x := hqx
    calc
      J (J x) = J (J ((D.pants a).projection z.val)) := congrArg (fun w => J (J w)) hx.symm
      _ = J ((D.pants a).projection (Jp a z.val)) := congrArg J (hproj a z)
      _ = (D.pants a).projection (Jp a (Jp a z.val)) := hproj a (E a z)
      _ = (D.pants a).projection z.val := congrArg (D.pants a).projection (hinv a z.val)
      _ = x := hx
  have hkernelProjection (a : Fin (2 * g - 2)) (z : (D.pants a).kernel) :
      (D.pants a).projection z.val ∈ (D.component a).val := by
    let H := pantsNielsenKernelHomeomorph M (D.component a).val (D.pants a).seed (D.pants a).pants
    obtain ⟨x, rfl⟩ := H.surjective z
    have hh := ((D.pants a).projection_eq_canonical _).trans
      (pantsNielsenExtensionProjection_kernelHomeomorph M (D.component a).val
        (D.pants a).seed (D.pants a).pants x)
    exact hh.symm ▸ x.property
  have hforward (a : Fin (2 * g - 2)) (x : X) (hx : x ∈ (D.component a).val) :
      J x ∈ (D.component a).val := by
    let H := pantsNielsenKernelHomeomorph M (D.component a).val (D.pants a).seed (D.pants a).pants
    let z := H ⟨x, hx⟩
    have hp : (D.pants a).projection z.val = x :=
      ((D.pants a).projection_eq_canonical _).trans
        (pantsNielsenExtensionProjection_kernelHomeomorph M (D.component a).val
          (D.pants a).seed (D.pants a).pants ⟨x, hx⟩)
    have hz : Jp a z.val ∈ (D.pants a).kernel := hK a ▸ mem_image_of_mem (Jp a) z.property
    rw [← hp, hproj a ⟨z.val, subset_closure z.property⟩]
    exact hkernelProjection a ⟨Jp a z.val, hz⟩
  have hcomponents (a : Fin (2 * g - 2)) : J '' (D.component a).val = (D.component a).val := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hforward a y hy
    · intro hx
      exact ⟨J x, hforward a x hx, hJi x⟩
  exact ⟨J, Jp, hJi, D.referenceClosedPantsHomeomorph_cuff_image E b hEb hpair,
    hcomponents, hanti, hK, hproj⟩

end LowDimensionalTopology.Geometry.Teichmuller
