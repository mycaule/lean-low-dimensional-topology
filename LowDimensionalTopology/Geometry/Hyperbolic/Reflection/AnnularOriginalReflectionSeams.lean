/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

Uses Wu Xiaobin's Li-Zhong-QC-formalization, fixed commit
1c0d5473c020b66ed5106331a38a61536760b9b2 (Apache-2.0), through its public
anticonformal-involution predicate; see THIRD_PARTY_NOTICES.md.
-/
module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularMirrorCommonPerpendiculars
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalClosedFixedUnion
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalCuffEndpoints
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalGeodesicArcs
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularPairDiscClosedCoreReflection
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularReflectionTorsion
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.ProjectedStrictInwardOrthogonalGerms

/-!
# Complete reflection seams on the given annular quotient

The existing boundary and signature hypotheses identify the three actual
cuffs. The same global reflection restricts to both the open core and its
closure, with three complete disjoint original geodesic seams and six regular
inward orthogonal endpoint germs. The cuffs are in cyclic order.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian Surfaces
open LowDimensionalTopology.Geometry.DiscreteGroups.Action

variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "P" => annularPairReflectionHalfPlaneData E r x hE hr hin hout
local notation "D" => HalfPlaneFuchsianGroup.cayleyData P
local notation "hNE" => annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
local notation "hFG" => annularPairReflectionDiscGroup_fg E r x hE hr hin hout
local notation "g" => annularDiscPeripheralWord E r x hE hr hin hout
local notation "S" => annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
local notation "Roriginal" => threeBoundaryQuotientRiemannSurface D
local notation "Moriginal" => threeBoundaryQuotientModel D
  (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
local notation "π" => HyperbolicSurfaceModel.halfPlaneCover Moriginal
local notation "C" => threeBoundaryOpenCore D hNE
local notation "J" => annularPairDiscQuotientReflection E r x hE hr hin hout
local notation "Jopen" => annularPairDiscCoreReflection E r x hE hr hin hout
local notation "Jbar" => annularPairDiscClosedCoreReflection E r x hE hr hin hout

/-- The given annular quotient has complete cyclically ordered reflection
seams in its original hyperbolic metric and atlas. Only its existing
peripheral boundary-hyperbolicity and signature inputs are assumed. -/
theorem annularPairOriginalReflectionSeams
    (hB : ∀ i : Fin 3, IsBoundaryHyperbolic (D).asFuchsianDisc (g i))
    (hsig : HasNielsenFuchsianSignature D hNE hFG 0 [] 0 3) :
    let Ac := (Roriginal).toRiemannAtlas.liftLocalHomeomorph
      (Subtype.val : C → MobiusDomainQuotient (D).domain)
      (isOpen_threeBoundaryOpenCore D hNE).isOpenEmbedding_subtypeVal.isLocalHomeomorph
    letI := Ac.toChartedSpace
    ∃ (q : Fin 3 → OriginalClosedGeodesic Moriginal)
      (s t : Fin 3 → MobiusDomainQuotient (D).domain)
      (arc : ∀ i : Fin 3, Path (s i) (t i)),
      IsCompact (closure C) ∧
      LiZhongQC.IsAnticonformalInvolution Jopen ∧ orderOf Jopen = 2 ∧ orderOf Jbar = 2 ∧
      (∀ i : Fin 3, Function.Injective ((q i).periodic.lift :
        AddCircle (1 : ℝ) → MobiusDomainQuotient (D).domain)) ∧
      Function.Injective (fun i => range (q i).curve) ∧
      range (fun i => range (q i).curve) =
        {T | ∃ z ∈ frontier C, connectedComponentIn (frontier C) z = T} ∧
      (∀ p : C, (Jbar ⟨p.val, subset_closure p.property⟩).val = (Jopen p).val) ∧
      Pairwise (fun i j : Fin 3 => Disjoint (range (arc i)) (range (arc j))) ∧
      (∀ i : Fin 3,
        IsOriginalGeodesicArc Moriginal (arc i) ∧ range (arc i) ⊆ closure C ∧
        (∀ a ∈ Ioo (0 : I) 1, arc i a ∈ C) ∧
        s i ∈ range (q i).curve ∧ t i ∈ range (q (i + 1)).curve ∧
        HasRegularOrthogonalInwardGerms Roriginal
          (range (arc i) ∩ C) (range (q i).curve) (s i) ∧
        HasRegularOrthogonalInwardGerms Roriginal
          (range (arc i) ∩ C) (range (q (i + 1)).curve) (t i)) ∧
      ((Subtype.val : closure C → MobiusDomainQuotient (D).domain) ''
        {p | Jbar p = p} = ⋃ i : Fin 3, range (arc i)) ∧
      (Subtype.val : C → MobiusDomainQuotient (D).domain) ''
        {p | Jopen p = p} = C ∩ ⋃ i : Fin 3, range (arc i) := by
  dsimp only
  obtain ⟨K12, K23, K31, p12, p21, p23, p32, p31, p13,
    h12, h21, h23, h32, h31, h13⟩ :=
    annularPairReflectionMirrors_exists_sixFeet E r x hE hr hin hout
  obtain ⟨hd01, hd02, hd12⟩ :=
    annularPairReflectionMirrors_hDisjoint E r x hE hr hin hout
  obtain ⟨n0, n1, n2⟩ := annular_common_perpendicular_feet_ne
    E r x (zero_lt_one.trans hE) hr hE ((add_pos zero_lt_one hr).trans hin)
      K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  have hnePoint {L N : HalfPlaneLine} {z w : ℍ}
      (hd : Disjoint L.carrier N.carrier) (hz : z ∈ L.carrier) (hw : w ∈ N.carrier) :
      z ≠ w := by
    rintro rfl
    exact disjoint_left.mp hd hz hw
  have n12 := hnePoint hd01.2.2 h12.1 h21.1
  have n23 := hnePoint hd12.2.2 h23.1 h32.1
  have n13 := hnePoint hd02.2.2 h13.1 h31.1
  obtain ⟨qo, hqo, hqo_inj, hqo_all, ht12, ht31, ht23,
    hp12, hp21, hp13, hp31, hp23, hp32⟩ :=
    annularSixFeet_original_cuff_endpoints E r x hE hr hin hout hB hsig
      K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  let e : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let q : Fin 3 → OriginalClosedGeodesic Moriginal := fun i => qo (e i)
  have hq0 : range (q 0).curve = π '' K12.carrier := ht12
  have hq1 : range (q 1).curve = π '' K23.carrier := ht23
  have hq2 : range (q 2).curve = π '' K31.carrier := ht31
  have hq_inj : Function.Injective (fun i => range (q i).curve) := hqo_inj.comp e.injective
  have hq_all : range (fun i => range (q i).curve) =
      {T | ∃ z ∈ frontier C, connectedComponentIn (frontier C) z = T} :=
    (e.surjective.range_comp (fun i => range (qo i).curve)).trans hqo_all
  let u : Fin 3 → ℍ := ![p21, p32, p13]
  let v : Fin 3 → ℍ := ![p23, p31, p12]
  let ur : Fin 3 → ℍ := ![p12, p21, p32]
  let vr : Fin 3 → ℍ := ![p13, p23, p31]
  let k : Fin 3 → Fin 3 := ![1, 2, 0]
  have hk : Function.Bijective k := by decide
  have hne (i : Fin 3) : u i ≠ v i := by
    fin_cases i
    · exact n1
    · exact n2.symm
    · exact n0.symm
  have hclosedMap (i : Fin 3) :
      π '' closedHSegment (u i) (v i) = π '' closedHSegment (ur (k i)) (vr (k i)) := by
    fin_cases i
    · rfl
    · rfl
    · exact congrArg (fun T => π '' T) (closedHSegment_comm n0.symm)
  have hopenMap (i : Fin 3) :
      π '' openHSegment (u i) (v i) = π '' openHSegment (ur (k i)) (vr (k i)) := by
    fin_cases i
    · rfl
    · rfl
    · exact congrArg (fun T => π '' T) (openHSegment_comm n0.symm)
  have hclosedUnion : (⋃ i, π '' closedHSegment (u i) (v i)) =
      ⋃ i, π '' closedHSegment (ur i) (vr i) :=
    (iUnion_congr hclosedMap).trans
      (hk.2.iUnion_comp (fun i => π '' closedHSegment (ur i) (vr i)))
  have hopenUnion : (⋃ i, π '' openHSegment (u i) (v i)) =
      ⋃ i, π '' openHSegment (ur i) (vr i) :=
    (iUnion_congr hopenMap).trans
      (hk.2.iUnion_comp (fun i => π '' openHSegment (ur i) (vr i)))
  have htorsion := annularReflectionTorsion E r x hE hr hin hout
  obtain ⟨hclosedRaw, hdisjointRaw⟩ := annularSixFeet_original_closedCore_fixed_union
    E r x hE hr hin hout htorsion hB hsig K12 K23 K31 p12 p21 p23 p32 p31 p13
      h12 h21 h23 h32 h31 h13
  have hclosed : {z : MobiusDomainQuotient (D).domain | z ∈ closure C ∧ J z = z} =
      ⋃ i, π '' closedHSegment (u i) (v i) := by
    rw [closure_threeBoundaryOpenCore D hNE]
    exact hclosedRaw.trans hclosedUnion.symm
  have hopen : {z : MobiusDomainQuotient (D).domain | z ∈ C ∧ J z = z} =
      ⋃ i, π '' openHSegment (u i) (v i) :=
    (annularSixFeet_original_openCore_fixed_union E r x hE hr hin hout htorsion hB
      K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13).trans hopenUnion.symm
  have hopenSub (i : Fin 3) : π '' openHSegment (u i) (v i) ⊆ C := by
    intro z hz
    have hz' : z ∈ {z : MobiusDomainQuotient (D).domain | z ∈ C ∧ J z = z} := by
      rw [hopen]
      exact mem_iUnion.mpr ⟨i, hz⟩
    exact hz'.1
  obtain ⟨hi0, hi1, hi2⟩ := annularSixFeet_orbitProjection_injOn_closed_mirror_segments
    E r x hE hr hin hout hB K12 K23 K31 p12 p21 p23 p32 p31 p13
      h12 h21 h23 h32 h31 h13
  let G := annularPairReflectionGroup E r x (zero_lt_one.trans hE) hr
  let Φ := annularPairCayleyOrbitHomeomorph E r x hE hr hin hout
  have hproj (z : ℍ) : Φ (orbitProjection G ℍ z) = π z :=
    annularPairCayleyOrbitHomeomorph_projection E r x hE hr hin hout z
  have htransfer {A : Set ℍ} (hi : InjOn (orbitProjection G ℍ) A) : InjOn π A := by
    intro z hz w hw he
    apply hi hz hw
    apply Φ.injective
    rw [hproj z, hproj w]
    exact he
  have hinj (i : Fin 3) : InjOn π (closedHSegment (u i) (v i)) := by
    fin_cases i
    · exact htransfer hi1
    · exact htransfer hi2
    · change InjOn π (closedHSegment p13 p12)
      rw [closedHSegment_comm n0.symm]
      exact htransfer hi0
  have hex (i : Fin 3) : ∃ arc : Path (π (u i)) (π (v i)),
      range arc = π '' closedHSegment (u i) (v i) ∧ IsOriginalGeodesicArc Moriginal arc := by
    obtain ⟨_c, arc, _hc, htrace, _hlen, harc⟩ :=
      (Moriginal).exists_original_geodesic_c1_arc_between (u i) (v i) (hne i) (hinj i)
    exact ⟨arc, htrace, harc⟩
  choose arc htrace harc using hex
  have harcUnion : (⋃ i, range (arc i)) = ⋃ i, π '' closedHSegment (u i) (v i) :=
    iUnion_congr htrace
  have hclosedMem (i : Fin 3) {z : MobiusDomainQuotient (D).domain}
      (hz : z ∈ range (arc i)) : z ∈ closure C ∧ J z = z := by
    change z ∈ {z : MobiusDomainQuotient (D).domain | z ∈ closure C ∧ J z = z}
    rw [hclosed]
    exact mem_iUnion.mpr ⟨i, (htrace i) ▸ hz⟩
  have hopenInto (i : Fin 3) : π '' openHSegment (u i) (v i) ⊆ range (arc i) ∩ C := by
    rintro z ⟨w, hw, rfl⟩
    refine ⟨?_, hopenSub i ⟨w, hw, rfl⟩⟩
    rw [htrace i]
    exact ⟨w, ((mem_openHSegment_iff (hne i)).mp hw).1, rfl⟩
  have hstartGerm (i : Fin 3) : HasRegularOrthogonalInwardGerms Roriginal
      (π '' openHSegment (u i) (v i)) (range (q i).curve) (π (u i)) := by
    fin_cases i
    · change HasRegularOrthogonalInwardGerms Roriginal
        (π '' openHSegment p21 p23) (range (q 0).curve) (π p21)
      rw [hq0]
      exact (Moriginal).regularOrthogonalInwardGerms_projected
        (S 1) K12 p21 p23 p12 h21 n1 n12.symm h23.1 h12.2.1
    · change HasRegularOrthogonalInwardGerms Roriginal
        (π '' openHSegment p32 p31) (range (q 1).curve) (π p32)
      rw [hq1]
      exact (Moriginal).regularOrthogonalInwardGerms_projected
        (S 2) K23 p32 p31 p23 h32 n2.symm n23.symm h31.1 h23.2.1
    · change HasRegularOrthogonalInwardGerms Roriginal
        (π '' openHSegment p13 p12) (range (q 2).curve) (π p13)
      rw [hq2]
      exact (Moriginal).regularOrthogonalInwardGerms_projected
        (S 0) K31 p13 p12 p31 h13 n0.symm n13 h12.1 h31.2.1
  have hendGerm (i : Fin 3) : HasRegularOrthogonalInwardGerms Roriginal
      (π '' openHSegment (u i) (v i)) (range (q (i + 1)).curve) (π (v i)) := by
    rw [openHSegment_comm (hne i)]
    fin_cases i
    · change HasRegularOrthogonalInwardGerms Roriginal
        (π '' openHSegment p23 p21) (range (q 1).curve) (π p23)
      rw [hq1]
      exact (Moriginal).regularOrthogonalInwardGerms_projected
        (S 1) K23 p23 p21 p32 h23 n1.symm n23 h21.1 h32.2.1
    · change HasRegularOrthogonalInwardGerms Roriginal
        (π '' openHSegment p31 p32) (range (q 2).curve) (π p31)
      rw [hq2]
      exact (Moriginal).regularOrthogonalInwardGerms_projected
        (S 2) K31 p31 p32 p13 h31 n2 n13.symm h32.1 h13.2.1
    · change HasRegularOrthogonalInwardGerms Roriginal
        (π '' openHSegment p12 p13) (range (q 0).curve) (π p12)
      rw [hq0]
      exact (Moriginal).regularOrthogonalInwardGerms_projected
        (S 0) K12 p12 p13 p21 h12 n0 n12 h13.1 h21.2.1
  refine ⟨q, (fun i => π (u i)), (fun i => π (v i)), arc,
    isCompact_closure_threeBoundaryOpenCore hsig,
    annularPairDiscCoreReflection_anticonformal E r x hE hr hin hout,
    annularPairDiscCoreReflection_orderOf E r x hE hr hin hout,
    annularPairDiscClosedCoreReflection_orderOf E r x hE hr hin hout,
    (fun i => (hqo (e i)).2.1), hq_inj, hq_all,
    annularPairDiscClosedCoreReflection_agrees E r x hE hr hin hout, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rw [htrace i, htrace j, hclosedMap i, hclosedMap j]
    exact hdisjointRaw (hk.1.ne hij)
  · intro i
    have hends : π (u i) ∈ range (q i).curve ∧ π (v i) ∈ range (q (i + 1)).curve := by
      fin_cases i
      · exact ⟨hp21, hp23⟩
      · exact ⟨hp32, hp31⟩
      · exact ⟨hp13, hp12⟩
    refine ⟨harc i, (fun _ hz => (hclosedMem i hz).1), ?_, hends.1, hends.2,
      (hstartGerm i).mono (hopenInto i) (subset_refl _),
      (hendGerm i).mono (hopenInto i) (subset_refl _)⟩
    intro a ha
    apply hopenSub i
    obtain ⟨w, hw, hpw⟩ := (htrace i) ▸ mem_range_self a
    refine ⟨w, (mem_openHSegment_iff (hne i)).mpr ⟨hw, ?_, ?_⟩, hpw⟩
    · intro hwu
      have hea : arc i a = arc i 0 :=
        hpw.symm.trans ((congrArg π hwu).trans (arc i).source.symm)
      exact (ne_of_gt ha.1) ((harc i).1 hea)
    · intro hwv
      have hea : arc i a = arc i 1 :=
        hpw.symm.trans ((congrArg π hwv).trans (arc i).target.symm)
      exact (ne_of_lt ha.2) ((harc i).1 hea)
  · exact (annularPairDiscClosedCoreReflection_fixedImage E r x hE hr hin hout).trans
      (hclosed.trans harcUnion.symm)
  · ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨p.property, ?_⟩
      rw [harcUnion, ← hclosed]
      exact ⟨subset_closure p.property, congrArg Subtype.val hp⟩
    · rintro ⟨hzC, hzarc⟩
      have hfix : J z = z := by
        rw [harcUnion, ← hclosed] at hzarc
        exact hzarc.2
      exact ⟨⟨z, hzC⟩, Subtype.ext hfix, rfl⟩

end LowDimensionalTopology.Geometry.Hyperbolic
