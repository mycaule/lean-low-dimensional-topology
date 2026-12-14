/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalPantsReflection
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalBoundaryGeodesics
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.RectifiableC1Compatibility

/-!
# Literal original BV lengths of the actual fixed annular seams

Continuous monotone onto reparametrizations preserve the complete original
atlas BV length, without absolute continuity. Any given embedded path with
the same entire image and endpoints as an actual original C1 seam therefore
has that literal length; the given path is retained.

The three actual fixed seams of the same original core have BV length equal
to their original six-foot distances. The genuine right hexagon gives their
cosine rules in the same three full-period peripheral translation lengths.
The original quotient, reflection, mirrors and fixed-set census are retained.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval ENNReal
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic

/-- Full original-atlas BV length is preserved under a genuine continuous
monotone onto change of the same compact parameter interval. -/
theorem HyperbolicSurfaceModel.rectifiableCurveLength_monotone_reparam
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    (M : HyperbolicSurfaceModel R) (q : RiemannSurfaceRectifiableCurvePiece R)
    (p : C(I, X)) (θ : I → I) (hθc : Continuous θ) (hθm : Monotone θ)
    (hθs : Function.Surjective θ) (hθ₀ : θ 0 = 0) (hθ₁ : θ 1 = 1)
    (hpoint : ∀ t : I, p t = q.curve (θ t)) :
    ∃ hp : R.toRiemannAtlas.IsRectifiableCurve p,
      M.rectifiableCurveLength ⟨p, hp⟩ = M.rectifiableCurveLength q := by
  let φ : ℝ → ℝ := fun t => (θ (projIcc 0 1 zero_le_one t) : ℝ)
  have hφc : Continuous φ := continuous_subtype_val.comp (hθc.comp continuous_projIcc)
  have hφm : Monotone φ := fun a b hab => hθm (monotone_projIcc zero_le_one hab)
  have hφmap : MapsTo φ (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun _ _ => (θ _).property
  have hBV := q.rectifiable.comp_monotone φ hφc.continuousOn (hφm.monotoneOn _) hφmap
  have hp : R.toRiemannAtlas.IsRectifiableCurve p := by
    apply hBV.congr
    intro t _ht
    change q.curve (projIcc 0 1 zero_le_one (φ t)) = p (projIcc 0 1 zero_le_one t)
    rw [projIcc_of_mem zero_le_one (θ (projIcc 0 1 zero_le_one t)).property]
    exact (hpoint _).symm
  let d := M.rectifiableCurveLift q
  obtain ⟨hda, hdb, hdpos, hdproj⟩ := M.rectifiableCurveLift_spec q
  change d.a = 0 at hda
  change d.b = 1 at hdb
  have hec : Continuous (fun t : I => d.curve (θ t)) :=
    d.continuous.comp_continuous (continuous_subtype_val.comp hθc)
      (fun t => by simpa only [hda, hdb] using (θ t).property)
  let e : C(I, ℍ) := ⟨fun t => ⟨d.curve (θ t), hdpos (θ t) (θ t).property⟩,
    hec.upperHalfPlaneMk _⟩
  have he (t : I) : M.halfPlaneCover (e t) = (⟨p, hp⟩ : RiemannSurfaceRectifiableCurvePiece R).curve t :=
    (hdproj (θ t)).trans (hpoint t).symm
  obtain ⟨c, hca, hcb, hcpoint, hclen⟩ :=
    M.exists_rectifiableCurve_of_continuous_lift ⟨p, hp⟩ e he
  have hφimage : φ '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := by
    apply subset_antisymm (fun _ hz => by obtain ⟨t, ht, rfl⟩ := hz; exact hφmap ht)
    intro t ht
    obtain ⟨u, hu⟩ := hθs ⟨t, ht⟩
    refine ⟨u, u.property, ?_⟩
    dsimp only [φ]
    rw [projIcc_of_mem zero_le_one u.property, hu]
  have hφ₀ : φ 0 = 0 := by
    dsimp only [φ]
    rw [projIcc_eq_zero.mpr le_rfl, hθ₀]
    rfl
  have hφ₁ : φ 1 = 1 := by
    dsimp only [φ]
    rw [projIcc_eq_one.mpr le_rfl, hθ₁]
    rfl
  have hw : c.weightedLength (fun ζ : ℂ => ENNReal.ofReal (1 / ζ.im)) =
      d.weightedLength (fun ζ : ℂ => ENNReal.ofReal (1 / ζ.im)) := by
    apply RectifiableCurve.weightedLength_eq_of_monotone_onto_reparam c d φ
    · simpa only [hca, hcb] using hφm.monotoneOn (Icc (0 : ℝ) 1)
    · simpa only [hca, hcb, hda, hdb] using hφimage
    · simpa only [hca, hda] using hφ₀
    · simpa only [hcb, hdb] using hφ₁
    · intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [hca, hcb] using ht
      rw [hcpoint ⟨t, ht'⟩]
      change d.curve (θ ⟨t, ht'⟩) = d.curve (φ t)
      rw [show φ t = (θ ⟨t, ht'⟩ : ℝ) by dsimp only [φ]; rw [projIcc_of_mem zero_le_one ht']]
  exact ⟨hp, hclen.symm.trans (hw.trans
    (M.rectifiableCurveLength_eq_of_lift q d hda hdb hdpos hdproj).symm)⟩

/-- A given embedded original path with the same whole image and endpoints as
an actual embedded C1 curve has the same full BV length. The original path is
retained; its genuine monotone reparametrization is produced topologically. -/
theorem HyperbolicSurfaceC1CurvePiece.rectifiable_length_of_same_embedded_path
    {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
    {M : HyperbolicSurfaceModel R} (c : HyperbolicSurfaceC1CurvePiece M)
    (hc : Function.Injective c.curve) (p : C(I, X)) (hp : Function.Injective p)
    (htrace : range p = range c.curve) (hstart : p 0 = c.curve 0) (hend : p 1 = c.curve 1) :
    ∃ hrect : R.toRiemannAtlas.IsRectifiableCurve p,
      M.rectifiableCurveLength ⟨p, hrect⟩ = ENNReal.ofReal c.length := by
  let := R.t2Space
  let e := (c.curve.continuous.isClosedEmbedding hc).isEmbedding.toHomeomorph
  let θ : I → I := fun t => e.symm ⟨p t, htrace ▸ mem_range_self t⟩
  have hθc : Continuous θ := e.symm.continuous.comp
    (p.continuous.subtype_mk (fun t => htrace ▸ mem_range_self t))
  have hpoint (t : I) : c.curve (θ t) = p t :=
    congrArg Subtype.val (e.apply_symm_apply ⟨p t, htrace ▸ mem_range_self t⟩)
  have hθinj : Function.Injective θ := by
    intro s t he
    apply hp
    exact (hpoint s).symm.trans ((congrArg c.curve he).trans (hpoint t))
  have hθ₀ : θ 0 = 0 := hc ((hpoint 0).trans hstart)
  have hθ₁ : θ 1 = 1 := hc ((hpoint 1).trans hend)
  have hθs : Function.Surjective θ := by
    intro u
    obtain ⟨t, ht⟩ : c.curve u ∈ range p := htrace.symm ▸ mem_range_self u
    exact ⟨t, hc ((hpoint t).trans ht)⟩
  have hθm : StrictMono θ := (hθc.strictMono_of_inj hθinj).resolve_right (by
    intro ha
    have hh := ha (show (0 : I) < 1 by exact zero_lt_one)
    rw [hθ₀, hθ₁] at hh
    exact (not_lt_of_ge (show (0 : I) ≤ 1 from zero_le_one)) hh)
  obtain ⟨hrect, hlen⟩ := M.rectifiableCurveLength_monotone_reparam c.toRectifiable p θ
    hθc hθm.monotone hθs hθ₀ hθ₁ (fun t => (hpoint t).symm)
  exact ⟨hrect, hlen.trans c.toRectifiable_length⟩

end LowDimensionalTopology.Geometry.Surfaces

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian Surfaces
variable (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
  (hin : 1 + r < x) (hout : x + r < E)
local notation "P" => annularPairReflectionHalfPlaneData E r x hE hr hin hout
local notation "D" => HalfPlaneFuchsianGroup.cayleyData P
local notation "R" => threeBoundaryQuotientRiemannSurface D
local notation "M" => threeBoundaryQuotientModel D
  (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
local notation "S" => annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
local notation "J" => annularPairDiscQuotientReflection E r x hE hr hin hout

/-- Any given embedded original path along the actual mirror segment has
its full original BV length equal to the same native foot distance. In
particular the path itself is retained when its original clock is singular. -/
theorem annularSixFeet_original_seam_rectifiable_length
    (K12 K23 K31 : HalfPlaneLine) (p12 p21 p23 p32 p31 p13 : ℍ)
    (h12 : (S 0).OrthogonalAt K12 p12) (h21 : (S 1).OrthogonalAt K12 p21)
    (h23 : (S 1).OrthogonalAt K23 p23) (h32 : (S 2).OrthogonalAt K23 p32)
    (h31 : (S 2).OrthogonalAt K31 p31) (h13 : (S 0).OrthogonalAt K31 p13)
    (i : Fin 3)
    (p : Path ((M).halfPlaneCover (![p12, p21, p32] i))
      ((M).halfPlaneCover (![p13, p23, p31] i)))
    (hp : Function.Injective p)
    (htrace : range p = (M).halfPlaneCover ''
      closedHSegment (![p12, p21, p32] i) (![p13, p23, p31] i)) :
    ∃ hrect : (R).toRiemannAtlas.IsRectifiableCurve p.toContinuousMap,
      (M).rectifiableCurveLength ⟨p.toContinuousMap, hrect⟩ =
        ENNReal.ofReal (dist (![p12, p21, p32] i) (![p13, p23, p31] i)) := by
  obtain ⟨c, a, hac, hatrace, hclen, haarc⟩ :=
    annularSixFeet_original_geodesic_c1_arcs E r x hE hr hin hout
      (annularDiscPeripheralWords_boundaryHyperbolic E r x hE hr hin hout)
      K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13 i
  have hc : Function.Injective c.curve := by
    intro u v he
    apply haarc.1
    rw [hac u, hac v]
    exact he
  have htr : range p.toContinuousMap = range c.curve :=
    htrace.trans (hatrace.symm.trans (congrArg Set.range (funext hac)))
  have hstart : p.toContinuousMap 0 = c.curve 0 :=
    p.source.trans (a.source.symm.trans (hac 0))
  have hend : p.toContinuousMap 1 = c.curve 1 :=
    p.target.trans (a.target.symm.trans (hac 1))
  obtain ⟨hrect, hlen⟩ := c.rectifiable_length_of_same_embedded_path hc
    p.toContinuousMap hp htr hstart hend
  exact ⟨hrect, hlen.trans (congrArg ENNReal.ofReal hclen)⟩

include hin hout in
/-- The actual six-foot seam distances satisfy the right-hexagon cosine
rules in the same three original full-period peripheral lengths. -/
theorem annularSixFeet_original_seam_cosine_rules
    (K12 K23 K31 : HalfPlaneLine) (p12 p21 p23 p32 p31 p13 : ℍ)
    (h12 : (S 0).OrthogonalAt K12 p12) (h21 : (S 1).OrthogonalAt K12 p21)
    (h23 : (S 1).OrthogonalAt K23 p23) (h32 : (S 2).OrthogonalAt K23 p32)
    (h31 : (S 2).OrthogonalAt K31 p31) (h13 : (S 0).OrthogonalAt K31 p13) :
    let T : Fin 3 → ℝ := fun i => hTranslationLength (hSLIsometry
      (annularPeripheralMatrix E r x (zero_lt_one.trans hE) hr i))
    (Real.cosh (dist p12 p13) * Real.sinh (T 0 / 2) * Real.sinh (T 1 / 2) =
      Real.cosh (T 2 / 2) + Real.cosh (T 0 / 2) * Real.cosh (T 1 / 2)) ∧
    (Real.cosh (dist p21 p23) * Real.sinh (T 0 / 2) * Real.sinh (T 2 / 2) =
      Real.cosh (T 1 / 2) + Real.cosh (T 0 / 2) * Real.cosh (T 2 / 2)) ∧
    (Real.cosh (dist p32 p31) * Real.sinh (T 1 / 2) * Real.sinh (T 2 / 2) =
      Real.cosh (T 0 / 2) + Real.cosh (T 1 / 2) * Real.cosh (T 2 / 2)) := by
  let T : Fin 3 → ℝ := fun i => hTranslationLength (hSLIsometry
    (annularPeripheralMatrix E r x (zero_lt_one.trans hE) hr i))
  change (Real.cosh (dist p12 p13) * Real.sinh (T 0 / 2) * Real.sinh (T 1 / 2) =
      Real.cosh (T 2 / 2) + Real.cosh (T 0 / 2) * Real.cosh (T 1 / 2)) ∧
    (Real.cosh (dist p21 p23) * Real.sinh (T 0 / 2) * Real.sinh (T 2 / 2) =
      Real.cosh (T 1 / 2) + Real.cosh (T 0 / 2) * Real.cosh (T 2 / 2)) ∧
    (Real.cosh (dist p32 p31) * Real.sinh (T 1 / 2) * Real.sinh (T 2 / 2) =
      Real.cosh (T 0 / 2) + Real.cosh (T 1 / 2) * Real.cosh (T 2 / 2))
  have hT₀ : T 0 / 2 = dist p12 p21 := by
    have hh := annularPeripheralMatrix_translationLength_eq E r x hE hr hin hout 0
    change T 0 = 2 * (S 1).lineDist (S 0) at hh
    rw [(S 1).lineDist_comm (S 0), (S 0).lineDist_eq_commonOrthogonal (S 1) K12 p12 p21 h12 h21] at hh
    linarith
  have hT₁ : T 1 / 2 = dist p31 p13 := by
    have hh := annularPeripheralMatrix_translationLength_eq E r x hE hr hin hout 1
    change T 1 = 2 * (S 0).lineDist (S 2) at hh
    rw [(S 0).lineDist_eq_commonOrthogonal (S 2) K31 p13 p31 h13 h31, dist_comm p13 p31] at hh
    linarith
  have hT₂ : T 2 / 2 = dist p23 p32 := by
    have hh := annularPeripheralMatrix_translationLength_eq E r x hE hr hin hout 2
    change T 2 = 2 * (S 2).lineDist (S 1) at hh
    rw [(S 2).lineDist_comm (S 1), (S 1).lineDist_eq_commonOrthogonal (S 2) K23 p23 p32 h23 h32] at hh
    linarith
  obtain ⟨Q, hvertex, _hside, _harea⟩ :=
    annularSixFeet_exists_rightHexagon_area E r x hE hr hin hout
      K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  have hcos := Q.cosine_rules_cyclic
  simp only [LowDimensionalTopology.Geometry.Polygon.RightHexagon.sideA₁,
    LowDimensionalTopology.Geometry.Polygon.RightHexagon.sideA₂,
    LowDimensionalTopology.Geometry.Polygon.RightHexagon.sideA₃,
    LowDimensionalTopology.Geometry.Polygon.RightHexagon.sideB₁,
    LowDimensionalTopology.Geometry.Polygon.RightHexagon.sideB₂,
    LowDimensionalTopology.Geometry.Polygon.RightHexagon.sideB₃,
    LowDimensionalTopology.Geometry.Polygon.RightHexagon.edgeLength, hvertex] at hcos
  change (Real.cosh (dist p32 p31) * Real.sinh (dist p31 p13) * Real.sinh (dist p23 p32) =
      Real.cosh (dist p12 p21) + Real.cosh (dist p31 p13) * Real.cosh (dist p23 p32)) ∧
    (Real.cosh (dist p21 p23) * Real.sinh (dist p12 p21) * Real.sinh (dist p23 p32) =
      Real.cosh (dist p31 p13) + Real.cosh (dist p12 p21) * Real.cosh (dist p23 p32)) ∧
    (Real.cosh (dist p13 p12) * Real.sinh (dist p12 p21) * Real.sinh (dist p31 p13) =
      Real.cosh (dist p23 p32) + Real.cosh (dist p12 p21) * Real.cosh (dist p31 p13)) at hcos
  rw [hT₀, hT₁, hT₂]
  exact ⟨by simpa only [dist_comm p13 p12] using hcos.2.2, hcos.2.1, hcos.1⟩

/-- The exact three fixed seams of the original closed core have their full
original-atlas BV lengths. Those measured lengths satisfy the cosine rules
in the same three actual full-period peripheral translation lengths. -/
theorem annularPair_original_fixed_seams_BV_lengths :
    ∃ u v : Fin 3 → ℍ,
      ∃ arc : (i : Fin 3) → Path ((M).halfPlaneCover (u i)) ((M).halfPlaneCover (v i)),
      ∃ hrect : ∀ i, (R).toRiemannAtlas.IsRectifiableCurve (arc i).toContinuousMap,
      (∀ i, u i ∈ (S i).carrier ∧ v i ∈ (S i).carrier ∧
        IsOriginalGeodesicArc M (arc i) ∧
        range (arc i) = (M).halfPlaneCover '' closedHSegment (u i) (v i) ∧
        (M).rectifiableCurveLength ⟨(arc i).toContinuousMap, hrect i⟩ =
          ENNReal.ofReal (dist (u i) (v i)) ∧
        ∀ t : I, J (arc i t) = arc i t) ∧
      Pairwise (fun i j => Disjoint (range (arc i)) (range (arc j))) ∧
      {z : MobiusDomainQuotient (D).domain | z ∈ threeBoundaryClosedCore D
        (annularPairReflectionDiscGroup_nonElementary E r x hE hr hin) ∧ J z = z} =
          ⋃ i : Fin 3, range (arc i) ∧
      let d : Fin 3 → ℝ := fun i =>
        ((M).rectifiableCurveLength ⟨(arc i).toContinuousMap, hrect i⟩).toReal
      let T : Fin 3 → ℝ := fun i => hTranslationLength (hSLIsometry
        (annularPeripheralMatrix E r x (zero_lt_one.trans hE) hr i))
      (Real.cosh (d 0) * Real.sinh (T 0 / 2) * Real.sinh (T 1 / 2) =
        Real.cosh (T 2 / 2) + Real.cosh (T 0 / 2) * Real.cosh (T 1 / 2)) ∧
      (Real.cosh (d 1) * Real.sinh (T 0 / 2) * Real.sinh (T 2 / 2) =
        Real.cosh (T 1 / 2) + Real.cosh (T 0 / 2) * Real.cosh (T 2 / 2)) ∧
      (Real.cosh (d 2) * Real.sinh (T 1 / 2) * Real.sinh (T 2 / 2) =
        Real.cosh (T 0 / 2) + Real.cosh (T 1 / 2) * Real.cosh (T 2 / 2)) := by
  classical
  obtain ⟨K12, K23, K31, p12, p21, p23, p32, p31, p13, h12, h21, h23, h32, h31, h13⟩ :=
    annularPairReflectionMirrors_exists_sixFeet E r x hE hr hin hout
  let u : Fin 3 → ℍ := ![p12, p21, p32]
  let v : Fin 3 → ℍ := ![p13, p23, p31]
  have hex (i : Fin 3) := annularSixFeet_original_geodesic_c1_arcs E r x hE hr hin hout
    (annularDiscPeripheralWords_boundaryHyperbolic E r x hE hr hin hout)
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13 i
  choose c arc hpc htrace _hC1length harc using hex
  have hBV (i : Fin 3) := annularSixFeet_original_seam_rectifiable_length E r x hE hr hin hout
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13 i (arc i) (harc i).1 (htrace i)
  choose hrect hlength using hBV
  obtain ⟨hclosed, hdisjoint⟩ := annularSixFeet_original_closedCore_fixed_union
    E r x hE hr hin hout (annularReflectionTorsion E r x hE hr hin hout)
    (annularDiscPeripheralWords_boundaryHyperbolic E r x hE hr hin hout)
    (annularPair_originalNielsenSignature E r x hE hr hin hout)
    K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13
  have hfixed : {z : MobiusDomainQuotient (D).domain | z ∈ threeBoundaryClosedCore D
        (annularPairReflectionDiscGroup_nonElementary E r x hE hr hin) ∧ J z = z} =
      ⋃ i : Fin 3, range (arc i) :=
    hclosed.trans (iUnion_congr htrace).symm
  have hmirror (i : Fin 3) : u i ∈ (S i).carrier ∧ v i ∈ (S i).carrier := by
    fin_cases i
    · exact ⟨h12.1, h13.1⟩
    · exact ⟨h21.1, h23.1⟩
    · exact ⟨h32.1, h31.1⟩
  let d : Fin 3 → ℝ := fun i =>
    ((M).rectifiableCurveLength ⟨(arc i).toContinuousMap, hrect i⟩).toReal
  have hd (i : Fin 3) : d i = dist (u i) (v i) := by
    dsimp only [d]
    rw [hlength i, ENNReal.toReal_ofReal dist_nonneg]
  refine ⟨u, v, arc, hrect, ?_, ?_, hfixed, ?_⟩
  · intro i
    refine ⟨(hmirror i).1, (hmirror i).2, harc i, htrace i, hlength i, ?_⟩
    intro t
    have hz : arc i t ∈ ⋃ j : Fin 3, range (arc j) := mem_iUnion.mpr ⟨i, mem_range_self t⟩
    exact (hfixed.symm ▸ hz).2
  · intro i j hij
    rw [htrace i, htrace j]
    exact hdisjoint hij
  · change (Real.cosh (d 0) * Real.sinh (_ / 2) * Real.sinh (_ / 2) = _) ∧
      (Real.cosh (d 1) * Real.sinh (_ / 2) * Real.sinh (_ / 2) = _) ∧
      (Real.cosh (d 2) * Real.sinh (_ / 2) * Real.sinh (_ / 2) = _)
    rw [hd 0, hd 1, hd 2]
    exact annularSixFeet_original_seam_cosine_rules E r x hE hr hin hout
      K12 K23 K31 p12 p21 p23 p32 p31 p13 h12 h21 h23 h32 h31 h13

end LowDimensionalTopology.Geometry.Hyperbolic
