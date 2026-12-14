module

public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.OriginalNielsenDoubleCharts
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.AnalyticOrientation
public import LowDimensionalTopology.Geometry.Hyperbolic.Models.HalfPlane.LocalIsometryClassification
public import LowDimensionalTopology.Geometry.Surfaces.Riemann.AnalyticIdentity
public import LowDimensionalTopology.External.LiZhongQC.Ch06.S22_RiemannSurfaces

/-!
# Positive interior charts and rigid transitions of the original double

The actual original interior embeds openly into either literal sheet. On
the positive sheet, each unfolded chart is an analytic homeomorphism for
the given original atlas, including its actual inverse. Two such doubled
charts consequently have genuinely distance-preserving transitions on the
positive part. The open-set rigidity theorem gives a single real GL action
there; the original complex charts force its determinant to be positive.
This file does not yet assert analytic compatibility across the seam.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Topology
open scoped UpperHalfPlane Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Surfaces

variable {S : Type} [TopologicalSpace S]

/-- The actual original open interior in either literal sheet. -/
def boundaryDoubleInteriorSheet (U : TopologicalSpace.Opens S) (b : Bool) :
    U → BoundaryDouble S (U : Set S)ᶜ :=
  fun u => Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (b, u.val)

theorem boundaryDoubleInteriorSheet_isOpenEmbedding (U : TopologicalSpace.Opens S) (b : Bool) :
    IsOpenEmbedding (boundaryDoubleInteriorSheet U b) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuous_quotient_mk'.comp (continuous_const.prodMk continuous_subtype_val)
  · intro u v huv
    exact Subtype.ext (Quotient.exact huv).1
  · intro V hV
    let q : Bool × S → BoundaryDouble S (U : Set S)ᶜ := Quotient.mk _
    have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
    apply hq.isOpen_preimage.mp
    have hpre : q ⁻¹'
        (boundaryDoubleInteriorSheet U b '' V) =
        Prod.fst ⁻¹' {b} ∩ Prod.snd ⁻¹' ((Subtype.val : U → S) '' V) := by
      ext p
      constructor
      · rintro ⟨u, hu, he⟩
        have h : boundaryDoubleSetoid S (U : Set S)ᶜ (b, u.val) p := Quotient.exact he
        have hb : b = p.1 := h.2.resolve_right (fun huB => huB u.property)
        exact ⟨hb.symm, u, hu, h.1⟩
      · rintro ⟨hb, u, hu, hx⟩
        refine ⟨u, hu, Quotient.sound ?_⟩
        exact ⟨hx, Or.inl hb.symm⟩
    rw [hpre]
    exact ((isOpen_discrete {b}).preimage continuous_fst).inter
      ((U.isOpen.isOpenMap_subtype_val V hV).preimage continuous_snd)

variable {U : TopologicalSpace.Opens S} {A : RiemannAtlas U}
  (input : OriginalGeodesicBoundaryInput U A)

def OriginalGeodesicBoundaryInput.positiveChart
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty) (u₀ : U) : OpenPartialHomeomorph U ℍ := by
  let : Nonempty U := ⟨u₀⟩
  exact ((boundaryDoubleInteriorSheet_isOpenEmbedding U true).toOpenPartialHomeomorph
    (boundaryDoubleInteriorSheet U true)).trans (input.doubleChart e he hne)

theorem OriginalGeodesicBoundaryInput.positiveChart_source
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty) (u₀ : U) :
    (input.positiveChart e he hne u₀).source = {u : U | u.val ∈ e.source} := by
  simp only [OriginalGeodesicBoundaryInput.positiveChart, OpenPartialHomeomorph.trans_source,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply, input.doubleChart_source,
    Set.univ_inter]
  rfl

theorem OriginalGeodesicBoundaryInput.positiveChart_apply
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty) (u₀ u : U) (hu : u.val ∈ e.source) :
    input.positiveChart e he hne u₀ u = (e u.val).val := by
  change input.doubleChart e he hne
    (Quotient.mk (boundaryDoubleSetoid S (U : Set S)ᶜ) (true, u.val)) = _
  rw [input.doubleChart_apply e he hne true u.val hu]
  rfl



def OriginalGeodesicBoundaryInput.positiveChartDomain
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty) (u₀ : U) : TopologicalSpace.Opens U :=
  ⟨(input.positiveChart e he hne u₀).source, (input.positiveChart e he hne u₀).open_source⟩

def OriginalGeodesicBoundaryInput.positiveChartRange
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty) (u₀ : U) : TopologicalSpace.Opens ℍ :=
  ⟨(input.positiveChart e he hne u₀).target, (input.positiveChart e he hne u₀).open_target⟩

def OriginalGeodesicBoundaryInput.positiveChartHomeomorph
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty) (u₀ : U) :
    input.positiveChartDomain e he hne u₀ ≃ₜ input.positiveChartRange e he hne u₀ :=
  (input.positiveChart e he hne u₀).toHomeomorphSourceTarget

theorem OriginalGeodesicBoundaryInput.positiveChartHomeomorph_analytic
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty) (u₀ : U) :
    letI := A.toChartedSpace
    letI := A.isManifold
    RiemannAnalyticMap
      (RiemannAtlas.ofManifold (input.positiveChartDomain e he hne u₀))
      (RiemannAtlas.ofManifold (input.positiveChartRange e he hne u₀))
      (input.positiveChartHomeomorph e he hne u₀) := by
  let := A.toChartedSpace
  let := A.isManifold
  let P := input.positiveChart e he hne u₀
  let V := input.positiveChartDomain e he hne u₀
  let W := input.positiveChartRange e he hne u₀
  let E : V ≃ₜ W := input.positiveChartHomeomorph e he hne u₀
  have hsource (u : V) : u.val.val ∈ e.source := by
    have hu : u.val ∈ P.source := u.property
    rw [input.positiveChart_source] at hu
    exact hu
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun u : V => (e u.val.val).val) := by
    intro u
    have heA := (input.analytic e he).contMDiffAt
      ((e.open_source.preimage continuous_subtype_val).mem_nhds (hsource u))
    have hc : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun v : V => ((e v.val.val).val : ℂ)) u :=
      (heA.mdifferentiableAt (by simp)).comp u
        ((contMDiff_subtype_val (I := 𝓘(ℂ)) (n := ω)).mdifferentiable (by simp) u)
    have hcomp := (UpperHalfPlane.mdifferentiableAt_ofComplex (e u.val.val).val.im_pos).comp u hc
    have heq : (UpperHalfPlane.ofComplex ∘ fun v : V => ((e v.val.val).val : ℂ)) =
        (fun v : V => (e v.val.val).val) := by
      funext v
      exact UpperHalfPlane.ofComplex_apply _
    rw [heq] at hcomp
    exact hcomp
  have hfun : (fun u : V => (E u).val) = (fun u : V => (e u.val.val).val) := by
    funext u
    exact input.positiveChart_apply e he hne u₀ u.val (hsource u)
  have hc : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun u : V => (E u).val) := by
    rw [hfun]
    exact (LiZhongQC.k22u_mdifferentiable_contMDiff hmd).of_le (by simp)
  have hE : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) E :=
    ((ContMDiff.subtypeVal_comp_iff W E).mp hc).mdifferentiable (by simp)
  exact riemannAnalyticMap_of_contMDiff_ofManifold
    (LiZhongQC.k22u_mdifferentiable_contMDiff hE)

theorem OriginalGeodesicBoundaryInput.positiveChartHomeomorph_symm_analytic
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty) (u₀ : U) :
    letI := A.toChartedSpace
    letI := A.isManifold
    RiemannAnalyticMap
      (RiemannAtlas.ofManifold (input.positiveChartRange e he hne u₀))
      (RiemannAtlas.ofManifold (input.positiveChartDomain e he hne u₀))
      (input.positiveChartHomeomorph e he hne u₀).symm := by
  let := A.toChartedSpace
  let := A.isManifold
  exact riemannAnalyticMap_homeomorph_symm _ (input.positiveChartHomeomorph_analytic e he hne u₀)



theorem OriginalGeodesicBoundaryInput.doubleChart_positive_point
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty) (x : BoundaryDouble S (U : Set S)ᶜ)
    (hx : x ∈ (input.doubleChart e he hne).source)
    (hpos : 0 < (input.doubleChart e he hne x).re) :
    ∃ u : U, x = boundaryDoubleInteriorSheet U true u ∧ u.val ∈ e.source := by
  induction x using Quotient.inductionOn with
  | h p =>
    rcases p with ⟨b, x⟩
    rw [input.doubleChart_source] at hx
    have hxe : x ∈ e.source := hx
    rw [input.doubleChart_apply e he hne b x hxe] at hpos
    cases b
    · change 0 < (UpperHalfPlane.J • (e x).val).re at hpos
      rw [originalHalfPlane_reflection_re] at hpos
      exact False.elim (by linarith [(e x).property])
    · change 0 < (e x).val.re at hpos
      have hxu : x ∈ U := (input.interior_iff e he x hxe).mpr hpos
      exact ⟨⟨x, hxu⟩, rfl, hxe⟩

def OriginalGeodesicBoundaryInput.doubleTransition
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty)
    (f : OpenPartialHomeomorph S originalBorderedHalfPlane) (hf : f ∈ input.charts)
    (hnf : f.source.Nonempty) : OpenPartialHomeomorph ℍ ℍ :=
  (input.doubleChart e he hne).symm.trans (input.doubleChart f hf hnf)

theorem OriginalGeodesicBoundaryInput.doubleTransition_original_interior
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty)
    (f : OpenPartialHomeomorph S originalBorderedHalfPlane) (hf : f ∈ input.charts)
    (hnf : f.source.Nonempty) (u : U) (hue : u.val ∈ e.source) (huf : u.val ∈ f.source) :
    (e u.val).val ∈ (input.doubleTransition e he hne f hf hnf).source ∧
      input.doubleTransition e he hne f hf hnf (e u.val).val = (f u.val).val := by
  let E := input.doubleChart e he hne
  let F := input.doubleChart f hf hnf
  let x := boundaryDoubleInteriorSheet U true u
  have hxE : x ∈ E.source := by rw [input.doubleChart_source]; exact hue
  have hxF : x ∈ F.source := by rw [input.doubleChart_source]; exact huf
  have hEx : E x = (e u.val).val := input.doubleChart_apply e he hne true u.val hue
  have hFx : F x = (f u.val).val := input.doubleChart_apply f hf hnf true u.val huf
  have hinv : E.symm (e u.val).val = x := by rw [← hEx, E.left_inv hxE]
  constructor
  · change (e u.val).val ∈ E.target ∧ E.symm (e u.val).val ∈ F.source
    exact ⟨hEx ▸ E.map_source hxE, hinv.symm ▸ hxF⟩
  · change F (E.symm (e u.val).val) = (f u.val).val
    rw [hinv, hFx]

theorem OriginalGeodesicBoundaryInput.doubleTransition_positive_point
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty)
    (f : OpenPartialHomeomorph S originalBorderedHalfPlane) (hf : f ∈ input.charts)
    (hnf : f.source.Nonempty) (z : ℍ)
    (hz : z ∈ (input.doubleTransition e he hne f hf hnf).source) (hpos : 0 < z.re) :
    ∃ u : U, u.val ∈ e.source ∧ u.val ∈ f.source ∧
      (e u.val).val = z ∧ (f u.val).val = input.doubleTransition e he hne f hf hnf z := by
  let E := input.doubleChart e he hne
  let F := input.doubleChart f hf hnf
  change z ∈ E.target ∧ E.symm z ∈ F.source at hz
  have hxE := E.map_target hz.1
  have hxpos : 0 < (E (E.symm z)).re := by rw [E.right_inv hz.1]; exact hpos
  obtain ⟨u, hu, hue⟩ := input.doubleChart_positive_point e he hne (E.symm z) hxE hxpos
  have huf : u.val ∈ f.source := by
    have hxF := hz.2
    rw [hu, input.doubleChart_source] at hxF
    exact hxF
  have huz : (e u.val).val = z := by
    have hright := E.right_inv hz.1
    rw [hu] at hright
    have hval : E (boundaryDoubleInteriorSheet U true u) = (e u.val).val :=
      input.doubleChart_apply e he hne true u.val hue
    exact hval.symm.trans hright
  refine ⟨u, hue, huf, huz, ?_⟩
  change (f u.val).val = F (E.symm z)
  rw [hu]
  exact (input.doubleChart_apply f hf hnf true u.val huf).symm

theorem OriginalGeodesicBoundaryInput.doubleTransition_positive_isometry
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty)
    (f : OpenPartialHomeomorph S originalBorderedHalfPlane) (hf : f ∈ input.charts)
    (hnf : f.source.Nonempty) (x y : ℍ)
    (hx : x ∈ (input.doubleTransition e he hne f hf hnf).source) (hxpos : 0 < x.re)
    (hy : y ∈ (input.doubleTransition e he hne f hf hnf).source) (hypos : 0 < y.re) :
    dist (input.doubleTransition e he hne f hf hnf x)
      (input.doubleTransition e he hne f hf hnf y) = dist x y := by
  let := input.metric.replaceTopology input.topology_eq
  obtain ⟨u, hue, huf, hux, hfx⟩ := input.doubleTransition_positive_point e he hne f hf hnf x hx hxpos
  obtain ⟨v, hve, hvf, hvy, hfy⟩ := input.doubleTransition_positive_point e he hne f hf hnf y hy hypos
  rw [← hfx, ← hfy, ← hux, ← hvy]
  exact ((input.local_isometry f hf).dist_eq (⟨u.val, huf⟩ : f.source)
    (⟨v.val, hvf⟩ : f.source)).trans
      ((input.local_isometry e he).dist_eq (⟨u.val, hue⟩ : e.source) (⟨v.val, hve⟩ : e.source)).symm

theorem OriginalGeodesicBoundaryInput.doubleTransition_exists_realGL_positive_part
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty)
    (f : OpenPartialHomeomorph S originalBorderedHalfPlane) (hf : f ∈ input.charts)
    (hnf : f.source.Nonempty)
    (hpos : ((input.doubleTransition e he hne f hf hnf).source ∩ {z : ℍ | 0 < z.re}).Nonempty) :
    ∃ g : GL (Fin 2) ℝ, ∀ z ∈ (input.doubleTransition e he hne f hf hnf).source,
      0 < z.re → g • z = input.doubleTransition e he hne f hf hnf z := by
  let T := input.doubleTransition e he hne f hf hnf
  have hV : IsOpen (T.source ∩ {z : ℍ | 0 < z.re}) :=
    T.open_source.inter (isOpen_lt continuous_const UpperHalfPlane.continuous_re)
  obtain ⟨g, hg⟩ := Hyperbolic.exists_realGL_eqOn_of_dist_eq_on_open hV hpos T
    (fun x hx y hy => input.doubleTransition_positive_isometry e he hne f hf hnf x y hx.1 hx.2 hy.1 hy.2)
  exact ⟨g, fun z hz hzp => hg z ⟨hz, hzp⟩⟩



theorem OriginalGeodesicBoundaryInput.doubleTransition_det_pos
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty)
    (f : OpenPartialHomeomorph S originalBorderedHalfPlane) (hf : f ∈ input.charts)
    (hnf : f.source.Nonempty) (g : GL (Fin 2) ℝ)
    (hg : ∀ z ∈ (input.doubleTransition e he hne f hf hnf).source,
      0 < z.re → g • z = input.doubleTransition e he hne f hf hnf z)
    (z : ℍ) (hz : z ∈ (input.doubleTransition e he hne f hf hnf).source) (hzpos : 0 < z.re) :
    0 < g.det.val := by
  let := A.toChartedSpace
  let := A.isManifold
  obtain ⟨u, hue, huf, huz, _hfu⟩ := input.doubleTransition_positive_point e he hne f hf hnf z hz hzpos
  let P := input.positiveChart e he hne u
  let V := input.positiveChartDomain e he hne u
  let W := input.positiveChartRange e he hne u
  let E : V ≃ₜ W := input.positiveChartHomeomorph e he hne u
  have huP : u ∈ P.source := by rw [input.positiveChart_source]; exact hue
  let uP : V := ⟨u, huP⟩
  let w₀ : W := E uP
  have hw₀ : w₀.val = z :=
    (input.positiveChart_apply e he hne u u hue).trans huz
  have hEu : E.symm w₀ = uP := E.symm_apply_apply uP
  have hback : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun w : W => (E.symm w).val) :=
    contMDiff_subtype_val.comp
      (input.positiveChartHomeomorph_symm_analytic e he hne u).contMDiff_ofManifold
  have hfc := (input.analytic f hf).contMDiffAt
    ((f.open_source.preimage continuous_subtype_val).mem_nhds huf)
  have hfc' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
      (fun v : U => ((f v.val).val : ℂ)) (E.symm w₀).val := by
    rw [hEu]
    exact hfc
  have hcomp₀ := hfc'.comp w₀ (hback.contMDiffAt (x := w₀))
  have hcomp : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
      (fun w : W => ((f (E.symm w).val.val).val : ℂ)) w₀ := hcomp₀
  have hnear : ∀ᶠ w in 𝓝 w₀, (E.symm w).val.val ∈ f.source := by
    apply (continuous_subtype_val.comp hback.continuous).continuousAt.eventually
    change f.source ∈ 𝓝 (E.symm w₀).val.val
    rw [hEu]
    exact f.open_source.mem_nhds huf
  have hevent : (fun w : W => ((g • w.val : ℍ) : ℂ)) =ᶠ[𝓝 w₀]
      (fun w : W => ((f (E.symm w).val.val).val : ℂ)) := by
    filter_upwards [hnear] with w hw
    let v : U := (E.symm w).val
    have hve : v.val ∈ e.source := by
      have hv : v ∈ P.source := (E.symm w).property
      rw [input.positiveChart_source] at hv
      exact hv
    have hew : (e v.val).val = w.val :=
      (input.positiveChart_apply e he hne u v hve).symm.trans
        (congrArg Subtype.val (E.apply_symm_apply w))
    have hT := input.doubleTransition_original_interior e he hne f hf hnf v hve hw
    have hwp : 0 < w.val.re := by
      rw [← hew]
      exact (input.interior_iff e he v.val hve).mp v.property
    have hsource : w.val ∈ (input.doubleTransition e he hne f hf hnf).source := hew ▸ hT.1
    have hgv : g • w.val = (f v.val).val :=
      (hg w.val hsource hwp).trans (by rw [← hew]; exact hT.2)
    exact congrArg (fun a : ℍ => (a : ℂ)) hgv
  have hgW : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
      (fun w : W => ((g • w.val : ℍ) : ℂ)) w₀ := hcomp.congr_of_eventuallyEq hevent
  have hgC : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
      (fun a : ℍ => ((g • a : ℍ) : ℂ)) w₀.val :=
    (contMDiffAt_subtype_iff (x := w₀)).mp hgW
  rw [hw₀] at hgC
  have hmd := (UpperHalfPlane.mdifferentiableAt_ofComplex (g • z : ℍ).im_pos).comp z
    (hgC.mdifferentiableAt (by simp))
  have hfun : (UpperHalfPlane.ofComplex ∘ fun a : ℍ => ((g • a : ℍ) : ℂ)) =
      (fun a : ℍ => g • a) := by
    funext a
    exact UpperHalfPlane.ofComplex_apply _
  rw [hfun] at hmd
  exact Hyperbolic.realGL_det_pos_of_mdifferentiableAt_smul g z hmd

theorem OriginalGeodesicBoundaryInput.doubleTransition_exists_analytic_realGL_positive_part
    (e : OpenPartialHomeomorph S originalBorderedHalfPlane) (he : e ∈ input.charts)
    (hne : e.source.Nonempty)
    (f : OpenPartialHomeomorph S originalBorderedHalfPlane) (hf : f ∈ input.charts)
    (hnf : f.source.Nonempty)
    (hpos : ((input.doubleTransition e he hne f hf hnf).source ∩ {z : ℍ | 0 < z.re}).Nonempty) :
    ∃ g : GL (Fin 2) ℝ, 0 < g.det.val ∧
      RiemannAnalyticMap (RiemannAtlas.ofManifold ℍ) (RiemannAtlas.ofManifold ℍ)
        (fun z : ℍ => g • z) ∧
      ∀ z ∈ (input.doubleTransition e he hne f hf hnf).source,
        0 < z.re → g • z = input.doubleTransition e he hne f hf hnf z := by
  obtain ⟨g, hg⟩ := input.doubleTransition_exists_realGL_positive_part e he hne f hf hnf hpos
  obtain ⟨a, ha, hap⟩ := hpos
  have hdet := input.doubleTransition_det_pos e he hne f hf hnf g hg a ha hap
  exact ⟨g, hdet, riemannAnalyticMap_of_contMDiff_ofManifold
    (LiZhongQC.k22u_mdifferentiable_contMDiff (UpperHalfPlane.mdifferentiable_smul hdet)), hg⟩

end LowDimensionalTopology.Geometry.Surfaces
