module

public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularIdealMirrorOrdinary
public import LowDimensionalTopology.Geometry.Fuchsian.LimitSet.EquivariantBoundaryIntervals
public import LowDimensionalTopology.Geometry.Fuchsian.Nielsen.NielsenConvexity

/-! Original maximal ordinary intervals for the literal annular boundary words. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped OnePoint UpperHalfPlane Pointwise

namespace LowDimensionalTopology.Geometry.Hyperbolic
open Mobius Fuchsian DiscreteGroups

/-- The same whole geometric reflection, now carrying its genuine sphere topology. -/
def HalfPlaneLine.globalReflectionHomeomorph (L : HalfPlaneLine) :
    ExtendedComplex ≃ₜ ExtendedComplex :=
  extendedComplexEuclideanHomeomorph.trans
    (L.realReflection.trans extendedComplexEuclideanHomeomorph.symm)

theorem HalfPlaneLine.globalReflectionHomeomorph_apply (L : HalfPlaneLine)
    (z : ExtendedComplex) : L.globalReflectionHomeomorph z = L.globalReflection • z := rfl

/-- All original mirrors normalize the unchanged original pair-product subgroup. -/
theorem annularPairReflectionGroup_mirrors_normalize (E r x : ℝ)
    (hE : 0 < E) (hr : 0 < r) (i : Fin 3) :
    halfPlaneLineReflectionIsometry (annularPairReflectionMirrors E r x hE hr i) ∈
      Subgroup.normalizer (annularPairReflectionGroup E r x hE hr : Set (ℍ ≃ᵢ ℍ)) := by
  let S := annularPairReflectionMirrors E r x hE hr
  let σ : Fin 3 → (ℍ ≃ᵢ ℍ) := fun j => halfPlaneLineReflectionIsometry (S j)
  let G := annularPairReflectionGroup E r x hE hr
  let N := Subgroup.normalizer (G : Set (ℍ ≃ᵢ ℍ))
  have hsq (j : Fin 3) : σ j * σ j = 1 := by
    simpa only [pow_two] using nativeLineReflection_square (S j)
  have hgen0 : σ 0 * σ 1 ∈ G := Subgroup.subset_closure (by simp [σ, S, annularPairReflectionMirrors])
  have hgen1 : σ 2 * σ 0 ∈ G := Subgroup.subset_closure (by simp [σ, S, annularPairReflectionMirrors])
  have hzero : σ 0 ∈ N := annularPairReflectionGroup_firstMirror_normalizes E r x hE hr
  change σ i ∈ N
  fin_cases i
  · exact hzero
  · change σ 1 ∈ N
    have hh := N.mul_mem hzero (G.le_normalizer hgen0)
    simpa only [← mul_assoc, hsq 0, one_mul] using hh
  · change σ 2 ∈ N
    have hh := N.mul_mem (G.le_normalizer hgen1) hzero
    simpa only [mul_assoc, hsq 0, mul_one] using hh

/-- Actual conjugation by one original mirror is an involutive equivalence
of the original native subgroup, not a new presentation of that subgroup. -/
def annularPairMirrorNativeConjugation (E r x : ℝ) (hE : 0 < E) (hr : 0 < r)
    (i : Fin 3) :
    annularPairReflectionGroup E r x hE hr ≃ annularPairReflectionGroup E r x hE hr := by
  let G := annularPairReflectionGroup E r x hE hr
  let s := halfPlaneLineReflectionIsometry (annularPairReflectionMirrors E r x hE hr i)
  have hsq : s * s = 1 := by
    simpa only [pow_two] using nativeLineReflection_square
      (annularPairReflectionMirrors E r x hE hr i)
  have hinv : s⁻¹ = s := inv_eq_of_mul_eq_one_left hsq
  have hn := annularPairReflectionGroup_mirrors_normalize E r x hE hr i
  let c : G → G := fun g => ⟨s * g.val * s, by
    have hh := (Subgroup.mem_normalizer_iff''.mp hn g.val).mp g.property
    change s⁻¹ * g.val * s ∈ G at hh
    simpa only [hinv] using hh⟩
  apply Function.Involutive.toPerm c
  intro g
  apply Subtype.ext
  change s * (s * g.val * s) * s = g.val
  calc
    _ = (s * s) * g.val * (s * s) := by group
    _ = _ := by rw [hsq, one_mul, mul_one]

/-- Every literal annular mirror preserves the actual ordinary boundary set
of the same source half-plane group. -/
theorem annularPairMirror_preserves_originalBoundaryOrdinary (E r x : ℝ)
    (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E)
    (i : Fin 3) :
    let P := annularPairReflectionHalfPlaneData E r x hE hr hin hout
    (annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr i).globalReflectionHomeomorph ''
      fuchsianBoundaryOrdinarySet P.asFuchsianDisc =
        fuchsianBoundaryOrdinarySet P.asFuchsianDisc := by
  let G := annularPairReflectionGroup E r x (zero_lt_one.trans hE) hr
  let F := nativeConformalSubgroupMobiusHom G
    (annularPairReflectionGroup_le_conformal E r x (zero_lt_one.trans hE) hr)
  let P := annularPairReflectionHalfPlaneData E r x hE hr hin hout
  let L := annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr i
  let s := halfPlaneLineReflectionIsometry L
  let e := L.globalReflectionHomeomorph
  let c := annularPairMirrorNativeConjugation E r x (zero_lt_one.trans hE) hr i
  let ι : G ≃* F.range := MonoidHom.ofInjective
    (nativeConformalSubgroupMobiusHom_isometry G
      (annularPairReflectionGroup_le_conformal E r x (zero_lt_one.trans hE) hr)).injective
  let σ : F.range ≃ F.range := ι.toEquiv.symm.trans (c.trans ι.toEquiv)
  have hsq : L.globalReflection * L.globalReflection = 1 := L.globalReflection_sq
  have he (g : F.range) (z : ExtendedComplex) : e (g • z) = σ g • e z := by
    obtain ⟨f, rfl⟩ := ι.surjective g
    have hσ : σ (ι f) = ι (c f) := by simp [σ]
    rw [hσ]
    have hf : (ι f).val = F f := MonoidHom.ofInjective_apply _
    have hcf : (ι (c f)).val = F (c f) := MonoidHom.ofInjective_apply _
    change e ((ι f).val.val z) = (ι (c f)).val.val (e z)
    rw [hf, hcf]
    change L.globalReflection • ((F f).val z) = (F (c f)).val (L.globalReflection • z)
    change L.globalReflection • ((nativeHalfPlaneExtension f.val).val z) =
      (nativeHalfPlaneExtension (s * f.val * s)).val (L.globalReflection • z)
    rw [map_mul, map_mul, ← L.globalReflection_eq_extension]
    change L.globalReflection • (nativeHalfPlaneExtension f.val • z) =
      (L.globalReflection * nativeHalfPlaneExtension f.val * L.globalReflection) •
        (L.globalReflection • z)
    simp only [mul_smul]
    have hzz : L.globalReflection • (L.globalReflection • z) = z := by
      rw [← mul_smul, hsq, one_smul]
    rw [hzz]
  have hcarrier : e '' P.asFuchsianDisc.carrier = P.asFuchsianDisc.carrier := by
    change L.globalReflection.val '' openHalfPlaneSet = openHalfPlaneSet
    rw [L.globalReflection_eq_extension]
    exact nativeHalfPlaneExtension_preserves s
  change e '' fuchsianBoundaryOrdinarySet P.asFuchsianDisc =
    fuchsianBoundaryOrdinarySet P.asFuchsianDisc
  exact fuchsianBoundaryOrdinarySet_image_of_equivariant P.asFuchsianDisc P.asFuchsianDisc
    (annularPair_originalHalfPlane_nonElementary E r x hE hr hin)
    (annularPair_originalHalfPlane_nonElementary E r x hE hr hin) e σ he hcarrier

/-- A real point of the original closed chamber is ordinary, including
its mirror endpoints. The limit-set trap and mirror exclusion are both used. -/
theorem annularPair_closedChamber_real_ordinary (E r x : ℝ)
    (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E)
    (y : ℝ) (hy1 : 1 ≤ |y|) (hyE : |y| ≤ E) (hyr : r ≤ |y - x|) :
    let P := annularPairReflectionHalfPlaneData E r x hE hr hin hout
    (((y : ℂ) : ExtendedComplex)) ∈ fuchsianBoundaryOrdinarySet P.asFuchsianDisc := by
  let P := annularPairReflectionHalfPlaneData E r x hE hr hin hout
  let S := annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
  let p : ExtendedComplex := (y : ℂ)
  change p ∈ frontier P.asFuchsianDisc.carrier ∧ p ∉ fuchsianLimitSet _
  constructor
  · change p ∈ frontier openHalfPlaneSet
    rw [nielsen_openHalfPlane_frontier]
    exact (coe_mem_halfPlaneIdealBoundary (y : ℂ)).mpr (Complex.ofReal_im y)
  · intro hlim
    have ht := annularPair_originalLimitSet_subset_idealMirrorCaps E r x hE hr hin hout hlim
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    have hbad (j : Fin 3) (hp : p ∈ (S j).extendedCircle.val) : False :=
      disjoint_left.mp (annularIdealMirror_extendedCircle_disjoint_limitSet
        E r x hE hr hin hout j) hp hlim
    have hn : ‖(y : ℂ)‖ = |y| := by rw [Complex.norm_real, Real.norm_eq_abs]
    have hnx : ‖(y : ℂ) - (x : ℂ)‖ = |y - x| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    fin_cases i
    · have he : ‖(y : ℂ)‖ = 1 := by
        apply le_antisymm
        · change p ∈ idealMirrorClosedBall 0 1 at hi
          have hh := (mem_idealMirrorClosedBall 0 y 1).mp hi
          simpa only [sub_zero] using hh
        · rwa [hn]
      apply hbad 0
      change (((y : ℂ) : ExtendedComplex)) ∈ complexCircle 0 1
      simpa only [complexCircle_coe, sub_zero] using he
    · have he : ‖(y : ℂ)‖ = E := by
        apply le_antisymm
        · rwa [hn]
        · change p ∈ idealMirrorClosedOutside E at hi
          exact (mem_idealMirrorClosedOutside y E).mp hi
      apply hbad 1
      change (((y : ℂ) : ExtendedComplex)) ∈ complexCircle 0 E
      simpa only [complexCircle_coe, sub_zero] using he
    · have he : ‖(y : ℂ) - (x : ℂ)‖ = r := by
        apply le_antisymm
        · change p ∈ idealMirrorClosedBall x r at hi
          exact (mem_idealMirrorClosedBall x y r).mp hi
        · rwa [hnx]
      apply hbad 2
      change (((y : ℂ) : ExtendedComplex)) ∈ complexCircle x r
      exact (complexCircle_coe x y r).mpr he

/-- Left endpoints of the three actual chamber gaps in the boundary-word order. -/
def annularBoundaryGapLeft (E r x : ℝ) : Fin 3 → ℝ := ![-E, 1, x + r]

/-- Right endpoints in the same word order (01,20,12). -/
def annularBoundaryGapRight (E r x : ℝ) : Fin 3 → ℝ := ![-1, x - r, E]

theorem annularBoundaryGapLeft_lt_right (E r x : ℝ)
    (hE : 1 < E) (hin : 1 + r < x) (hout : x + r < E)
    (i : Fin 3) : annularBoundaryGapLeft E r x i < annularBoundaryGapRight E r x i := by
  fin_cases i
  · change -E < -1
    exact neg_lt_neg hE
  · change 1 < x - r
    linarith
  · exact hout

/-- The three entire closed real chamber gaps are in the actual original
ordinary boundary set. The intervals are not themselves declared maximal. -/
theorem annularBoundaryGap_closedInterval_ordinary (E r x : ℝ)
    (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E)
    (i : Fin 3) (y : ℝ)
    (hy : y ∈ Icc (annularBoundaryGapLeft E r x i) (annularBoundaryGapRight E r x i)) :
    let P := annularPairReflectionHalfPlaneData E r x hE hr hin hout
    (((y : ℂ) : ExtendedComplex)) ∈ fuchsianBoundaryOrdinarySet P.asFuchsianDisc := by
  apply annularPair_closedChamber_real_ordinary E r x hE hr hin hout y
  all_goals
    fin_cases i <;> dsimp [annularBoundaryGapLeft, annularBoundaryGapRight] at hy
  all_goals obtain ⟨hyl, hyr'⟩ := hy
  · rw [abs_of_neg (by linarith : y < 0)]
    linarith
  · rw [abs_of_pos (by linarith : 0 < y)]
    linarith
  · rw [abs_of_pos (by linarith : 0 < y)]
    linarith
  · rw [abs_of_neg (by linarith : y < 0)]
    linarith
  · rw [abs_of_pos (by linarith : 0 < y)]
    linarith
  · rw [abs_of_pos (by linarith : 0 < y)]
    linarith
  · rw [abs_of_neg (by linarith : y - x < 0)]
    linarith
  · rw [abs_of_neg (by linarith : y - x < 0)]
    linarith
  · rw [abs_of_pos (by linarith : 0 < y - x)]
    linarith

/-- The actual maximal component containing the left endpoint of the given gap. -/
def annularOriginalBoundaryInterval (E r x : ℝ) (hE : 1 < E) (hr : 0 < r)
    (hin : 1 + r < x) (hout : x + r < E) (i : Fin 3) : Set ExtendedComplex :=
  let P := annularPairReflectionHalfPlaneData E r x hE hr hin hout
  connectedComponentIn (fuchsianBoundaryOrdinarySet P.asFuchsianDisc)
    (((annularBoundaryGapLeft E r x i : ℝ) : ℂ) : ExtendedComplex)

theorem annularOriginalBoundaryInterval_isInterval (E r x : ℝ)
    (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E)
    (i : Fin 3) :
    let P := annularPairReflectionHalfPlaneData E r x hE hr hin hout
    IsFuchsianIntervalOfDiscontinuity P.asFuchsianDisc
      (annularOriginalBoundaryInterval E r x hE hr hin hout i) := by
  apply isFuchsianIntervalOfDiscontinuity_component _
    (annularPair_originalHalfPlane_nonElementary E r x hE hr hin)
  apply annularBoundaryGap_closedInterval_ordinary E r x hE hr hin hout i
  exact ⟨le_rfl, (annularBoundaryGapLeft_lt_right E r x hE hin hout i).le⟩

theorem annularOriginalBoundaryInterval_contains_closedGap (E r x : ℝ)
    (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E)
    (i : Fin 3) :
    (fun y : ℝ => (((y : ℂ) : ExtendedComplex))) ''
      Icc (annularBoundaryGapLeft E r x i) (annularBoundaryGapRight E r x i) ⊆
        annularOriginalBoundaryInterval E r x hE hr hin hout i := by
  let b : ℝ → ExtendedComplex := fun y => ((y : ℂ) : ExtendedComplex)
  have hb : Continuous b := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  apply (isPreconnected_Icc.image b hb.continuousOn).subset_connectedComponentIn
  · exact mem_image_of_mem b
      ⟨le_rfl, (annularBoundaryGapLeft_lt_right E r x hE hin hout i).le⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact annularBoundaryGap_closedInterval_ordinary E r x hE hr hin hout i y hy

theorem circle_globalReflection_real_add_radius_fixed (c r : ℝ) (hr : 0 < r) :
    (HalfPlaneLine.circle c r hr).globalReflection •
        (((c + r : ℝ) : ℂ) : ExtendedComplex) = (((c + r : ℝ) : ℂ) : ExtendedComplex) := by
  change (((c + r : ℝ) : ℂ) : ExtendedComplex) ∈
    Function.fixedPoints (euclideanToComplexHom (HalfPlaneLine.circle c r hr).realReflection)
  rw [HalfPlaneLine.realReflection_fixedPoints]
  change (((c + r : ℝ) : ℂ) : ExtendedComplex) ∈ complexCircle c r
  rw [complexCircle_coe]
  have he : ((c + r : ℝ) : ℂ) - c = (r : ℂ) := by push_cast; ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

theorem circle_globalReflection_real_sub_radius_fixed (c r : ℝ) (hr : 0 < r) :
    (HalfPlaneLine.circle c r hr).globalReflection •
        (((c - r : ℝ) : ℂ) : ExtendedComplex) = (((c - r : ℝ) : ℂ) : ExtendedComplex) := by
  change (((c - r : ℝ) : ℂ) : ExtendedComplex) ∈
    Function.fixedPoints (euclideanToComplexHom (HalfPlaneLine.circle c r hr).realReflection)
  rw [HalfPlaneLine.realReflection_fixedPoints]
  change (((c - r : ℝ) : ℂ) : ExtendedComplex) ∈ complexCircle c r
  rw [complexCircle_coe]
  have he : ((c - r : ℝ) : ℂ) - c = -(r : ℂ) := by push_cast; ring
  rw [he, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

/-- The mirror fixing the left end of each original chamber gap. -/
def annularBoundaryGapLeftMirror : Fin 3 → Fin 3 := ![1, 0, 2]

/-- The mirror fixing the right end. Right times left is the original word. -/
def annularBoundaryGapRightMirror : Fin 3 → Fin 3 := ![0, 2, 1]

theorem annularBoundaryGapLeft_mirror_fixed (E r x : ℝ)
    (hE : 0 < E) (hr : 0 < r) (i : Fin 3) :
    (annularPairReflectionMirrors E r x hE hr (annularBoundaryGapLeftMirror i)).globalReflection •
      (((annularBoundaryGapLeft E r x i : ℝ) : ℂ) : ExtendedComplex) =
        (((annularBoundaryGapLeft E r x i : ℝ) : ℂ) : ExtendedComplex) := by
  fin_cases i <;> dsimp [annularBoundaryGapLeft, annularBoundaryGapLeftMirror,
    annularPairReflectionMirrors]
  · simpa only [zero_sub] using circle_globalReflection_real_sub_radius_fixed 0 E hE
  · simpa only [zero_add, Complex.ofReal_one] using
      circle_globalReflection_real_add_radius_fixed 0 1 zero_lt_one
  · exact circle_globalReflection_real_add_radius_fixed x r hr

theorem annularBoundaryGapRight_mirror_fixed (E r x : ℝ)
    (hE : 0 < E) (hr : 0 < r) (i : Fin 3) :
    (annularPairReflectionMirrors E r x hE hr (annularBoundaryGapRightMirror i)).globalReflection •
      (((annularBoundaryGapRight E r x i : ℝ) : ℂ) : ExtendedComplex) =
        (((annularBoundaryGapRight E r x i : ℝ) : ℂ) : ExtendedComplex) := by
  fin_cases i <;> dsimp [annularBoundaryGapRight, annularBoundaryGapRightMirror,
    annularPairReflectionMirrors]
  · simpa only [zero_sub] using circle_globalReflection_real_sub_radius_fixed 0 1 zero_lt_one
  · exact circle_globalReflection_real_sub_radius_fixed x r hr
  · simpa only [zero_add] using circle_globalReflection_real_add_radius_fixed 0 E hE

/-- Both adjacent original mirror reflections preserve the same genuine
maximal ordinary component, using their actual fixed endpoints in that component. -/
theorem annularOriginalBoundaryInterval_adjacent_mirrors_preserve (E r x : ℝ)
    (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E)
    (i : Fin 3) :
    let S := annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
    let I := annularOriginalBoundaryInterval E r x hE hr hin hout i
    (S (annularBoundaryGapLeftMirror i)).globalReflectionHomeomorph '' I = I ∧
      (S (annularBoundaryGapRightMirror i)).globalReflectionHomeomorph '' I = I := by
  let P := annularPairReflectionHalfPlaneData E r x hE hr hin hout
  let O := fuchsianBoundaryOrdinarySet P.asFuchsianDisc
  let S := annularPairReflectionMirrors E r x (zero_lt_one.trans hE) hr
  let a : ExtendedComplex := (annularBoundaryGapLeft E r x i : ℂ)
  let b : ExtendedComplex := (annularBoundaryGapRight E r x i : ℂ)
  have hab := (annularBoundaryGapLeft_lt_right E r x hE hin hout i).le
  have ha : a ∈ O := annularBoundaryGap_closedInterval_ordinary E r x hE hr hin hout i _ ⟨le_rfl, hab⟩
  have hb : b ∈ O := annularBoundaryGap_closedInterval_ordinary E r x hE hr hin hout i _ ⟨hab, le_rfl⟩
  have hba : b ∈ connectedComponentIn O a :=
    annularOriginalBoundaryInterval_contains_closedGap E r x hE hr hin hout i
      (mem_image_of_mem (fun y : ℝ => (((y : ℂ) : ExtendedComplex))) ⟨hab, le_rfl⟩)
  have hsame : connectedComponentIn O a = connectedComponentIn O b := connectedComponentIn_eq hba
  have hpres (j : Fin 3) (p : ExtendedComplex) (hp : p ∈ O)
      (hfix : (S j).globalReflection • p = p) :
      (S j).globalReflectionHomeomorph '' connectedComponentIn O p = connectedComponentIn O p := by
    rw [(S j).globalReflectionHomeomorph.image_connectedComponentIn hp,
      annularPairMirror_preserves_originalBoundaryOrdinary E r x hE hr hin hout j]
    exact congrArg (connectedComponentIn O) hfix
  change (S (annularBoundaryGapLeftMirror i)).globalReflectionHomeomorph ''
      connectedComponentIn O a = connectedComponentIn O a ∧
    (S (annularBoundaryGapRightMirror i)).globalReflectionHomeomorph ''
      connectedComponentIn O a = connectedComponentIn O a
  constructor
  · exact hpres _ a ha (annularBoundaryGapLeft_mirror_fixed E r x (zero_lt_one.trans hE) hr i)
  · rw [hsame]
    exact hpres _ b hb (annularBoundaryGapRight_mirror_fixed E r x (zero_lt_one.trans hE) hr i)

end LowDimensionalTopology.Geometry.Hyperbolic
