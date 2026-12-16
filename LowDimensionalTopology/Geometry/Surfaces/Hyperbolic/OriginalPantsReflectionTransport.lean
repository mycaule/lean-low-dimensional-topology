module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalPantsWholeModelEquivalence
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AnalyticModelGeodesicTransport
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AnalyticHomeomorphCurveGerms
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AntianalyticMapTransport
public import LowDimensionalTopology.Geometry.Surfaces.Topology.HomeomorphInvolutionTransport
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalPantsReflection

/-! Transport the complete actual annular reflection, closed seams and
regular right-angle endpoint germs through a whole analytic comparison.
The original pants reflection is coupled through its literal chosen-lift
kernel homeomorphism, in the prescribed original complex atlases. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Fuchsian

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X)
  (hP : IsHyperbolicPairOfPants M P) (z : M.discCover ⁻¹' P)
  (E r x : ℝ) (hE : 1 < E) (hr : 0 < r) (hin : 1 + r < x) (hout : x + r < E)
local notation "G" => HalfPlaneFuchsianGroup.cayleyData (annularPairReflectionHalfPlaneData E r x hE hr hin hout)
local notation "hNE" => annularPairReflectionDiscGroup_nonElementary E r x hE hr hin
local notation "Q" => MobiusDomainQuotient (UnitDiscFuchsianGroup.domain G)
local notation "RQ" => threeBoundaryQuotientRiemannSurface G
local notation "N" => threeBoundaryQuotientModel G (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
local notation "C" => threeBoundaryOpenCore G hNE
local notation "V" => PantsNielsenExtension M P z
local notation "RV" => pantsNielsenExtensionRiemannSurface M P z
local notation "K" => pantsNielsenKernel M P z
local notation "Φ" => pantsNielsenKernelHomeomorph M P z hP
local notation "J₀" => annularPairDiscCoreReflection E r x hE hr hin hout
local notation "Jb₀" => annularPairDiscClosedCoreReflection E r x hE hr hin hout
local notation "JQ" => annularPairDiscQuotientReflection E r x hE hr hin hout

/-- An actual whole analytic comparison transports every field of the
original reflection statement, retaining the actual kernel identification. -/
theorem originalPantsReflection_of_annular_whole_equivalence
    (f : V ≃ₜ Q) (hf : RiemannAnalyticMap (RV).toRiemannAtlas (RQ).toRiemannAtlas f)
    (hfK : f '' K = C) :
    let : ChartedSpace ℂ ↥P :=
      (pantsOriginalRiemannSurface M P hP).toRiemannAtlas.toChartedSpace
    ∃ (B : HyperbolicSurfaceModel RV) (J : ↥P ≃ₜ ↥P)
      (Jbar : ↥(closure K) ≃ₜ ↥(closure K))
      (q : Fin 3 → OriginalClosedGeodesic B) (s t : Fin 3 → V)
      (D : ∀ i : Fin 3, Path (s i) (t i)),
      IsCompact (closure K) ∧
      LiZhongQC.IsAnticonformalInvolution J ∧ orderOf J = 2 ∧ orderOf Jbar = 2 ∧
      (∀ i : Fin 3,
        Function.Injective ((q i).periodic.lift : AddCircle (1 : ℝ) → V)) ∧
      Function.Injective (fun i => range (q i).curve) ∧
      range (fun i => range (q i).curve) =
        {T : Set V | ∃ x ∈ frontier K, connectedComponentIn (frontier K) x = T} ∧
      (∀ p : ↥P,
        (Jbar ⟨(Φ p).val, subset_closure (Φ p).property⟩).val = (Φ (J p)).val) ∧
      Pairwise (fun i j : Fin 3 => Disjoint (range (D i)) (range (D j))) ∧
      (∀ i : Fin 3,
        IsOriginalGeodesicArc B (D i) ∧ range (D i) ⊆ closure K ∧
        (∀ u ∈ Ioo (0 : I) 1, D i u ∈ K) ∧
        s i ∈ range (q i).curve ∧ t i ∈ range (q (i + 1)).curve ∧
        HasRegularOrthogonalInwardGerms RV (range (D i) ∩ K) (range (q i).curve) (s i) ∧
        HasRegularOrthogonalInwardGerms RV
          (range (D i) ∩ K) (range (q (i + 1)).curve) (t i)) ∧
      ((Subtype.val : ↥(closure K) → V) '' {u | Jbar u = u} =
        ⋃ i : Fin 3, range (D i)) ∧
      (fun p : ↥P => (Φ p).val) '' {p | J p = p} = K ∩ ⋃ i : Fin 3, range (D i) := by
  classical
  let F := f.symm
  have hF : RiemannAnalyticMap (RQ).toRiemannAtlas (RV).toRiemannAtlas F :=
    riemannAnalyticMap_homeomorph_symm f hf
  have hFC : F '' C = K := by
    calc
      F '' C = f.symm '' (f '' K) := congrArg (fun T => f.symm '' T) hfK.symm
      _ = K := f.symm_image_image _
  have hFcl : F '' closure C = closure K := by rw [F.image_closure, hFC]
  let Fc : C ≃ₜ K := (F.image C).trans (Homeomorph.setCongr hFC)
  let Fb : closure C ≃ₜ closure K := (F.image (closure C)).trans (Homeomorph.setCongr hFcl)
  let Fp : C ≃ₜ P := Fc.trans (Φ).symm
  let Ac := (RQ).toRiemannAtlas.liftLocalHomeomorph (Subtype.val : C → Q)
    (isOpen_threeBoundaryOpenCore G hNE).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hFc : RiemannAnalyticMap Ac (pantsNielsenKernelRiemannSurface M P z hP).toRiemannAtlas Fc :=
    RiemannAnalyticMap.liftLocalHomeomorph (Subtype.val : C → Q) (Subtype.val : K → V)
      (isOpen_threeBoundaryOpenCore G hNE).isOpenEmbedding_subtypeVal.isLocalHomeomorph
      (isOpen_pantsNielsenKernel M P z hP).isOpenEmbedding_subtypeVal.isLocalHomeomorph
      F Fc hF Fc.continuous (fun _ => rfl)
  have hFp : RiemannAnalyticMap Ac (pantsOriginalRiemannSurface M P hP).toRiemannAtlas Fp :=
    (pantsNielsenKernelHomeomorph_symm_analytic M P z hP).comp hFc
  have hJQ : RiemannAntianalyticMap (RQ).toRiemannAtlas (RQ).toRiemannAtlas JQ :=
    ⟨(JQ).continuous, annularPairDiscQuotientReflection_conj_differentiableOn_chart E r x hE hr hin hout⟩
  have hJc : RiemannAntianalyticMap Ac Ac J₀ :=
    RiemannAntianalyticMap.liftLocalHomeomorph (Subtype.val : C → Q) (Subtype.val : C → Q)
      (isOpen_threeBoundaryOpenCore G hNE).isOpenEmbedding_subtypeVal.isLocalHomeomorph
      (isOpen_threeBoundaryOpenCore G hNE).isOpenEmbedding_subtypeVal.isLocalHomeomorph
      JQ J₀ hJQ (J₀).continuous (fun _ => rfl)
  let J := homeomorphConjugation Fp J₀
  let Jbar := homeomorphConjugation Fb Jb₀
  let B := (N).mapAnalyticHomeomorph F hF
  obtain ⟨q₀, s₀, t₀, arc₀, hcompact, hanti₀, horder₀, hbOrder₀,
      hq₀, hq₀inj, hq₀all, hcouple₀, hdisj₀, harcs₀, hfixedb₀, hfixed₀⟩ :=
    annularPairOriginalReflectionSeams_unconditional E r x hE hr hin hout
  have himages (i : Fin 3) := (q₀ i).exists_simple_homeomorphic_image (hq₀ i) B F (fun _ => rfl)
  choose q hq using himages
  let s := fun i => F (s₀ i)
  let t := fun i => F (t₀ i)
  let arc : ∀ i : Fin 3, Path (s i) (t i) := fun i => (arc₀ i).map F.continuous
  have harc (i : Fin 3) : range (arc i) = F '' range (arc₀ i) := range_comp F (arc₀ i)
  have hΦFp (p : C) : Φ (Fp p) = Fc p := (Φ).apply_symm_apply (Fc p)
  have hΦinv (p : P) : (Φ p).val = F ((Fp.symm p).val) := by
    have h := congrArg Subtype.val (hΦFp (Fp.symm p))
    rwa [Fp.apply_symm_apply] at h
  have hJinv : Function.Involutive J := homeomorphConjugation_involutive Fp J₀ hanti₀.1
  have hJanti : RiemannAntianalyticMap (pantsOriginalRiemannSurface M P hP).toRiemannAtlas
      (pantsOriginalRiemannSurface M P hP).toRiemannAtlas J := hJc.conjugate Fp hFp
  refine ⟨B, J, Jbar, q, s, t, arc, ?_, hJanti.isAnticonformalInvolution J hJinv,
    ?_, ?_, fun i => (hq i).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hFcl ▸ hcompact.image F.continuous
  · exact (homeomorphConjugation_orderOf Fp J₀).trans horder₀
  · exact (homeomorphConjugation_orderOf Fb Jb₀).trans hbOrder₀
  · intro i j hij
    apply hq₀inj
    apply Set.image_injective.mpr F.injective
    rw [← (hq i).2.2.1, ← (hq j).2.2.1]
    exact hij
  · calc
      range (fun i => range (q i).curve) = range (fun i => F '' range (q₀ i).curve) :=
        congrArg range (funext fun i => (hq i).2.2.1)
      _ = (fun T : Set Q => F '' T) '' range (fun i => range (q₀ i).curve) :=
        range_comp (fun T : Set Q => F '' T) (fun i => range (q₀ i).curve)
      _ = _ := by rw [hq₀all, frontier_component_census_image, hFC]
  · intro p
    let a : C := Fp.symm p
    have hpre : Fb.symm ⟨(Φ p).val, subset_closure (Φ p).property⟩ =
        ⟨a.val, subset_closure a.property⟩ := by
      apply Fb.injective
      apply Subtype.ext
      change (Fb (Fb.symm ⟨(Φ p).val, subset_closure (Φ p).property⟩)).val = F a.val
      rw [Fb.apply_symm_apply]
      exact hΦinv p
    change F ((Jb₀ (Fb.symm ⟨(Φ p).val, subset_closure (Φ p).property⟩)).val) = (Φ (Fp (J₀ (Fp.symm p)))).val
    rw [hpre, hcouple₀ a, hΦFp]
    rfl
  · intro i j hij
    rw [harc, harc]
    exact Set.disjoint_image_of_injective F.injective (hdisj₀ hij)
  · intro i
    obtain ⟨hgeo, hcl, hint, hs, ht, hgs, hgt⟩ := harcs₀ i
    refine ⟨hgeo.mapAnalyticHomeomorph F hF, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [harc, ← hFcl]
      exact image_mono hcl
    · intro u hu
      have hv := mem_image_of_mem F (hint u hu)
      rw [hFC] at hv
      exact hv
    · rw [(hq i).2.2.1]
      exact mem_image_of_mem F hs
    · rw [(hq (i + 1)).2.2.1]
      exact mem_image_of_mem F ht
    · have hh := hgs.map_analyticHomeomorph F hF
      rw [Set.image_inter F.injective, hFC, ← harc, ← (hq i).2.2.1] at hh
      exact hh
    · have hh := hgt.map_analyticHomeomorph F hF
      rw [Set.image_inter F.injective, hFC, ← harc, ← (hq (i + 1)).2.2.1] at hh
      exact hh
  · change Subtype.val '' {u | homeomorphConjugation Fb Jb₀ u = u} = _
    rw [homeomorphConjugation_fixed_set, image_image]
    change (fun u : closure C => F u.val) '' {u | Jb₀ u = u} = _
    rw [← image_image F Subtype.val, hfixedb₀, image_iUnion]
    congr 1
    funext i
    exact (harc i).symm
  · change (fun p : P => (Φ p).val) '' {p | homeomorphConjugation Fp J₀ p = p} = _
    rw [homeomorphConjugation_fixed_set, image_image]
    have heq : (fun p : C => (Φ (Fp p)).val) = fun p : C => F p.val :=
      funext fun p => congrArg Subtype.val (hΦFp p)
    rw [heq, ← image_image F Subtype.val, hfixed₀, Set.image_inter F.injective, hFC, image_iUnion]
    congr 1
    congr 1
    funext i
    exact (harc i).symm

end LowDimensionalTopology.Geometry.Surfaces
