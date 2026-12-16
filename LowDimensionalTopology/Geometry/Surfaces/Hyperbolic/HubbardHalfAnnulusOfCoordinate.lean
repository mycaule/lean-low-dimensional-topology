module
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardConvexCutCompletion
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.AnalyticModelTransport
public import LowDimensionalTopology.Geometry.Hyperbolic.Convexity.ModelCoordinates
public import LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardCutInclusion
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardConvexCutCompletion
import all LowDimensionalTopology.Geometry.Surfaces.Hyperbolic.HubbardCutInclusion

/-! An actual analytic annulus coordinate with its exact open/closed side
images supplies the full metric half-annulus alternative for the real cut.
The target hyperbolic model is constructed in the given round-annulus atlas,
and its length formula follows from the actual convex covering preimage. -/

public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane ENNReal
namespace LowDimensionalTopology.Geometry.Surfaces
open Hyperbolic Mobius
open LowDimensionalTopology.Geometry.Teichmuller

variable {X : Type} [TopologicalSpace X] {R : RiemannSurface X}
  (M : HyperbolicSurfaceModel R) (P : Set X) (s : M.discCover ⁻¹' P)

/-- Exact annulus coordinates upgrade the actual convex cut completion to
the original metric half-annulus contract, including its retained boundary. -/
theorem hubbardHalfAnnulusAlternative_of_coordinate
    (hP : IsOpen P) (hconn : IsPathConnected P)
    (hconv : HConvex ((pantsNielsenExtensionModel M P s).halfPlaneCover ⁻¹'
      pantsNielsenKernel M P s))
    (ρ : ℝ) (hρ : 1 < ρ)
    (e : PantsNielsenExtension M P s ≃ₜ LiZhongQC.annulus 1 (ρ ^ 2))
    (he : RiemannAnalyticMap (pantsNielsenExtensionRiemannSurface M P s).toRiemannAtlas
      (roundAnnulusSurface (ρ ^ 2) (one_lt_pow₀ hρ (by decide : (2 : ℕ) ≠ 0))).toRiemannAtlas e)
    (hclosed : e '' closure (pantsNielsenKernel M P s) = hubbardHalfAnnulus ρ)
    (hopen : e '' pantsNielsenKernel M P s = {w | ρ < ‖w.val‖}) :
    HubbardHalfAnnulusAlternative (hubbardConvexCutCompletion M P s hP hconn hconv) := by
  let N := pantsNielsenExtensionModel M P s
  let K := pantsNielsenKernel M P s
  let Nρ := N.mapAnalyticHomeomorph e he
  let E := hubbardCutClosedKernelHomeomorph M P s
  let er : closure K ≃ₜ hubbardHalfAnnulus ρ :=
    (e.image (closure K)).trans (Homeomorph.setCongr hclosed)
  let F := E.trans er
  have hF (a : HubbardCut M P s) : (F a).val = e (E a).val := rfl
  have hpre : Nρ.halfPlaneCover ⁻¹' hubbardHalfAnnulus ρ = N.halfPlaneCover ⁻¹' closure K := by
    ext z
    change e (N.halfPlaneCover z) ∈ hubbardHalfAnnulus ρ ↔ N.halfPlaneCover z ∈ closure K
    rw [← hclosed]
    exact e.injective.mem_set_image
  have hc : HConvex (Nρ.halfPlaneCover ⁻¹' hubbardHalfAnnulus ρ) := by
    rw [hpre, N.halfPlaneCover_covering.isLocalHomeomorph.isOpenMap.preimage_closure_eq_closure_preimage
      N.halfPlaneCover_covering.continuous]
    exact hconv.closure
  refine ⟨ρ, hρ, Nρ, F, ?_, ?_⟩
  · intro a b
    rw [Nρ.hubbardPieceLengthInf_eq_distance_of_hConvex_preimage (hubbardHalfAnnulus ρ) hc]
    have hdist : Nρ.distance (F a).val (F b).val = N.distance (E a).val (E b).val := by
      rw [hF, hF]
      exact N.mapAnalyticHomeomorph_distance e he _ _
    rw [hdist]
    change (letI := hubbardCutClosedMetric M P s; edist a b) = _
    let := N.metricSpace
    let := hubbardCutClosedMetric M P s
    rw [edist_dist]
    rfl
  · ext w
    constructor
    · rintro ⟨v, ⟨a, rfl⟩, rfl⟩
      change ρ < ‖(F (hubbardCutInclusion M P s hP hconn a)).val.val‖
      rw [hF]
      change ρ < ‖(e ((hubbardCutClosedKernelHomeomorph M P s)
        (hubbardCutInclusion M P s hP hconn a)).val).val‖
      simp only [hubbardCutInclusion, Function.comp_apply, Homeomorph.apply_symm_apply]
      have hm : e (openLiftKernelHomeomorph M P s hP hconn a).val ∈ e '' K :=
        mem_image_of_mem e (openLiftKernelHomeomorph M P s hP hconn a).property
      rw [hopen] at hm
      exact hm
    · intro hw
      have hw' : w.val ∈ e '' K := hopen.symm ▸ hw
      obtain ⟨y, hy, hyw⟩ := hw'
      obtain ⟨a, ha⟩ := (openLiftKernelHomeomorph M P s hP hconn).surjective ⟨y, hy⟩
      refine ⟨hubbardCutInclusion M P s hP hconn a, ⟨a, rfl⟩, ?_⟩
      apply Subtype.ext
      rw [hF]
      change e ((hubbardCutClosedKernelHomeomorph M P s)
        (hubbardCutInclusion M P s hP hconn a)).val = w.val
      simp only [hubbardCutInclusion, Function.comp_apply, Homeomorph.apply_symm_apply]
      rw [ha]
      exact hyw

end LowDimensionalTopology.Geometry.Surfaces
