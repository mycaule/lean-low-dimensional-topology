/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalCutNielsenCore
public import LowDimensionalTopology.Geometry.Fuchsian.Nielsen.NielsenSharpArea
public import LowDimensionalTopology.Geometry.Fuchsian.Signature.FirstKindShortSignatures
public import LowDimensionalTopology.Geometry.Fuchsian.Signature.FuchsianSignatureOrders

/-! The actual exact-stabilizer signatures of finite cuts of a closed
original surface have no elliptics and no cusps. Positive genuine core area
forces at least three boundary ends whenever the capped genus is zero. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian

/-- Compactness of the unchanged original surface excludes actual parabolic
members of its actual uniformizing group. -/
theorem HyperbolicSurfaceModel.no_parabolic_of_closed
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    (M : HyperbolicSurfaceModel R.toRiemannSurface) (f : complexMobiusGroup)
    (hf : f ∈ M.group) : ¬ MobiusParabolic f := by
  let := R.compactSpace
  let := R.t2Space
  let := R.toRiemannSurface.toRiemannAtlas.toChartedSpace
  intro hpar
  obtain ⟨A, hAf, hdeck⟩ := M.exists_deck_matrix_of_disc_group ⟨f, hf⟩
  have hparDisc : MobiusParabolic (discCayleyMobius A) := by rw [hAf]; exact hpar
  have hparA : MobiusParabolic (realSLMobius A) :=
    (mobiusParabolic_isConj (isConj_iff.mpr ⟨cayleyMobius, rfl⟩)).mpr hparDisc
  have hA := hparA.1
  obtain ⟨Γ, hΓ, hp⟩ := M.exists_halfPlaneCover_uniformization
  have hAΓ : A ∈ Γ := (hΓ A).mpr hdeck
  have hA1 : A ≠ 1 := by intro h; exact hA (by rw [h, map_one])
  have hAm1 : A ≠ -1 := by intro h; exact hA (by rw [h, realSLMobius_neg, map_one])
  have hhyper := LiZhongQC.s27f_hyp hp hAΓ hA1 hAm1
  have habs : 2 < |Matrix.trace A.val| := by
    simpa only [LiZhongQC.IsHyperbolic, LiZhongQC.slTrace, Matrix.trace_fin_two] using hhyper
  have htrace := (realSLMobius_parabolic_iff A hA).mp hparA
  nlinarith [sq_abs (Matrix.trace A.val)]

/-- Every exact lift stabilizer inherits absence of cusps from the same
original compact quotient, independently of pants recognition. -/
theorem HyperbolicSurfaceModel.geodesicComplement_parabolicClasses_isEmpty
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    (M : HyperbolicSurfaceModel R.toRiemannSurface) (P : Set X) (s : M.discCover ⁻¹' P) :
    IsEmpty (FuchsianCyclicConjugacyClasses
      (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M P s)).asFuchsianDisc .parabolic) := by
  apply (fuchsianCyclicConjugacyClasses_isEmpty_iff _ .parabolic).mpr
  intro f hf
  exact M.no_parabolic_of_closed f hf.1

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Fuchsian
open Hyperbolic Mobius

/-- Absence of actual elliptic elements forces the signature's literal
elliptic order list to be empty. -/
theorem HasNielsenFuchsianSignature.orders_eq_nil_of_no_elliptic
    {H : Subgroup complexMobiusGroup} {P : UnitDiscFuchsianGroup H}
    {hNE : DiscreteGroups.IsNonElementary H} {hFG : H.FG}
    {g : ℕ} {orders : List ℕ} {c t : ℕ}
    (hSig : HasNielsenFuchsianSignature P hNE hFG g orders c t)
    (hno : ∀ f ∈ H, ¬ MobiusElliptic f) : orders = [] := by
  let : Finite (FuchsianCyclicConjugacyClasses P.asFuchsianDisc .elliptic) :=
    finitelyGenerated_unitDisc_cyclic_classes_finite P hNE hFG .elliptic
  have hnil := (fuchsianEllipticOrderList_eq_nil_iff P.asFuchsianDisc).mpr hno
  obtain ⟨_w, _hw, _hwN, _J, _hc, _hv, _n, _S, _hr, _hg, hPerm, _hp, _ht⟩ := hSig
  apply List.eq_nil_of_length_eq_zero
  rw [hPerm.length_eq, hnil]
  rfl

/-- The actual absence of parabolic classes makes the signature cusp count
zero, including its original geometrically chosen capping. -/
theorem HasNielsenFuchsianSignature.cusps_eq_zero_of_isEmpty
    {H : Subgroup complexMobiusGroup} {P : UnitDiscFuchsianGroup H}
    {hNE : DiscreteGroups.IsNonElementary H} {hFG : H.FG}
    {g : ℕ} {orders : List ℕ} {c t : ℕ}
    (hSig : HasNielsenFuchsianSignature P hNE hFG g orders c t)
    [IsEmpty (FuchsianCyclicConjugacyClasses P.asFuchsianDisc .parabolic)] : c = 0 := by
  obtain ⟨_w, _hw, _hwN, _J, _hc, _hv, _n, _S, _hr, _hg, _ho, hp, _ht⟩ := hSig
  simpa using hp

/-- A genuine cuspfree elliptic-free genus-zero Nielsen signature has at
least three actual boundary ends, by its positive actual core area. -/
theorem HasNielsenFuchsianSignature.boundary_ge_three_of_genus_zero
    {H : Subgroup complexMobiusGroup} {P : UnitDiscFuchsianGroup H}
    {hNE : DiscreteGroups.IsNonElementary H} {hFG : H.FG} {t : ℕ}
    (hSig : HasNielsenFuchsianSignature P hNE hFG 0 [] 0 t) : 3 ≤ t := by
  obtain ⟨w, hw, _hwN⟩ := exists_dirichlet_center_in_nielsenCore P hNE
  have hD := dirichletDomain_fundamental P w hw
  have hpos := ENNReal.toReal_pos
    (ne_of_gt (finitelyGenerated_nielsenCoreArea_pos P hNE hFG hD))
    (finitelyGenerated_nielsenCoreArea_ne_top P hNE hFG hD)
  rw [hSig.area hD] at hpos
  simp only [Nat.cast_zero, mul_zero, List.map_nil, List.sum_nil, add_zero, zero_sub] at hpos
  have ht : (2 : ℝ) < t := by nlinarith [Real.pi_pos]
  have ht' : 2 < t := by exact_mod_cast ht
  omega

end LowDimensionalTopology.Geometry.Fuchsian

namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius Fuchsian DiscreteGroups

/-- The original closed genus and the actual finite cut produce a signature
of the same exact-stabilizer extension, with its real elliptic and cusp counts
already zero and its entire literal kernel retained as that same open core. -/
theorem HyperbolicSurfaceModel.geodesicComplement_exists_nielsenSignature
    {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
    (M : HyperbolicSurfaceModel R.toRiemannSurface) {g : ℕ}
    (hg : 2 ≤ g) (hgenus : R.HasGenus g)
    (L : Set (Set X)) (hL : L.Finite) (hdis : L.Pairwise Disjoint)
    (hgeo : ∀ C ∈ L, ∃ q : OriginalClosedGeodesic M,
      Function.Injective (q.periodic.lift : AddCircle (1 : ℝ) → X) ∧ range q.curve = C)
    (P : Set X) (hP : P ∈ geodesicComplementComponents L) (s : M.discCover ⁻¹' P) :
    ∃ (hNE : IsNonElementary (pantsNielsenStabilizer M P s))
      (hFG : (pantsNielsenStabilizer M P s).FG) (k t : ℕ),
      HasNielsenFuchsianSignature (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M P s))
        hNE hFG k [] 0 t ∧
      pantsNielsenKernel M P s =
        threeBoundaryOpenCore (originalHyperbolicDiscGroup (pantsNielsenExtensionModel M P s)) hNE := by
  let N := pantsNielsenExtensionModel M P s
  let Q := originalHyperbolicDiscGroup N
  obtain ⟨hNE, hFG, _hclosed, hopen⟩ :=
    M.geodesicComplement_exists_nielsenCore_geometry hg hgenus L hL hdis hgeo P hP s
  obtain ⟨k, orders, c, t, hSig⟩ := finitelyGenerated_hasNielsenFuchsianSignature Q hNE hFG
  have ho : orders = [] := hSig.orders_eq_nil_of_no_elliptic
    (fun f hf hell => N.no_elliptic f hf hell.1 hell)
  let : IsEmpty (FuchsianCyclicConjugacyClasses Q.asFuchsianDisc .parabolic) :=
    M.geodesicComplement_parabolicClasses_isEmpty P s
  have hc : c = 0 := hSig.cusps_eq_zero_of_isEmpty
  subst orders c
  exact ⟨hNE, hFG, k, t, hSig, hopen⟩

end LowDimensionalTopology.Geometry.Surfaces
