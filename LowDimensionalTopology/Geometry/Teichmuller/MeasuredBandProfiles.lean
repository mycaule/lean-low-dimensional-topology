/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.MeasuredPlaqueCoordinates

/-! Real length profiles in a product neighborhood, including one-sided rectangular bands. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology MeasureTheory
open scoped Manifold ContDiff
namespace LowDimensionalTopology.Geometry.Teichmuller.Measured
open Surfaces Filter
open scoped ENNReal NNReal

open Metric

variable {X : Type} [TopologicalSpace X] {R : ClosedRiemannSurface X}
  {F : SingularMeasuredFoliation R}


structure Profile (d : ℝ) where
  value : ℝ → ℝ
  continuous : ContinuousOn value (Icc (-d) d)
  mono : StrictMonoOn value (Icc (-d) d)
  zero : value 0 = 0

instance {d : ℝ} : CoeFun (Profile d) fun _ => ℝ → ℝ := ⟨Profile.value⟩

variable {d : ℝ} {D : Set ℂ} {E : X → ℂ} {φ : ℂ → X}

def fromUnit (d : ℝ) (t : unitInterval) := interpolation (-d) d t
def toUnit (d x : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one ((x + d) / (2 * d))

theorem fromUnit_mem (hd : 0 < d) (t : unitInterval) : fromUnit d t ∈ Icc (-d) d :=
  interpolation_mem (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) _

theorem toUnit_coe (hd : 0 < d) {x : ℝ} (hx : x ∈ Icc (-d) d) :
    (toUnit d x : ℝ) = (x + d) / (2 * d) := by
  have hm : (x + d) / (2 * d) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hx.1]) (by positivity),
      (div_le_iff₀ (by positivity : 0 < 2 * d)).mpr (by linarith [hx.2])⟩
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hm)

theorem continuous_toUnit (d : ℝ) : Continuous (toUnit d) :=
  continuous_projIcc.comp (show Continuous fun x : ℝ => (x + d) / (2 * d) by fun_prop)

theorem from_toUnit (hd : 0 < d) {x : ℝ} (hx : x ∈ Icc (-d) d) :
    fromUnit d (toUnit d x) = x := by
  unfold fromUnit interpolation
  rw [toUnit_coe hd hx]
  field_simp
  ring

theorem toUnit_mono (hd : 0 < d) : StrictMonoOn (toUnit d) (Icc (-d) d) := by
  intro x hx y hy h
  change (toUnit d x : ℝ) < (toUnit d y : ℝ)
  rw [toUnit_coe hd hx, toUnit_coe hd hy]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

def profile (hF : F.IsNondegenerate) (a : F.atlas.TransverseArc) (hd : 0 < d) : Profile d where
  value x := coordinate F a (toUnit d x) - coordinate F a (toUnit d 0)
  continuous := (((continuous_coordinate hF a).comp (continuous_toUnit d)).sub continuous_const).continuousOn
  mono _ hx _ hy h := sub_lt_sub_right (strictMono_coordinate hF a (toUnit_mono hd hx hy h)) _
  zero := sub_self _

structure Frame (D : Set ℂ) (E : X → ℂ) (φ : ℂ → X) : Prop where
  inverse : LeftInvOn E φ D
  continuous : ContinuousOn φ D
  reverse : ContinuousOn E (φ '' D)

theorem Frame.mem (h : Frame D E φ) {x : X} (hx : x ∈ φ '' D) : E x ∈ D := by
  obtain ⟨w, hw, rfl⟩ := hx
  rwa [h.inverse hw]

theorem Frame.right_inv (h : Frame D E φ) {x : X} (hx : x ∈ φ '' D) : φ (E x) = x := by
  obtain ⟨w, hw, rfl⟩ := hx
  rw [h.inverse hw]

structure VerticalBand (d b : ℝ) (D : Set ℂ) : Prop where
  line : ∀ x ∈ Icc (-d) d, Complex.mk x b ∈ D
  bound : ∀ z ∈ D, z.re ∈ Icc (-d) d
  slide : ∀ z ∈ D, ∀ t : unitInterval, Complex.mk z.re (interpolation z.im b t) ∈ D

theorem continuous_complex_mk {Y : Type*} [TopologicalSpace Y] {f g : Y → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => Complex.mk (f x) (g x) := by
  have he : (fun x => Complex.mk (f x) (g x)) = fun x => (f x : ℂ) + (g x : ℂ) * Complex.I := by
    funext x
    apply Complex.ext <;> simp
  rw [he]
  fun_prop


theorem Frame.profile {b : ℝ} (hF : F.IsNondegenerate) (hd : 0 < d)
    (h : Frame D E φ) (hb : VerticalBand d b D)
    (hr : PlaqueKey F (fun x => (E x).re) (φ '' D)) :
    ∃ P : Profile d, Calibrated F (fun x => P (E x).re) (φ '' D) := by
  let L (t : unitInterval) := Complex.mk (fromUnit d t) b
  have hL (t) : L t ∈ D := hb.line _ (fromUnit_mem hd t)
  have hLc : Continuous L := continuous_complex_mk
    (by unfold fromUnit interpolation; fun_prop) continuous_const
  have hi : Function.Injective ((fun x => (E x).re) ∘ φ ∘ L) := by
    intro s t hst
    change (E (φ (L s))).re = (E (φ (L t))).re at hst
    rw [h.inverse (hL s), h.inverse (hL t)] at hst
    simp only [L, fromUnit, interpolation] at hst
    apply Subtype.ext
    nlinarith
  obtain ⟨a, ha⟩ := hr.exists_arc _ (h.continuous.comp_continuous hLc hL)
    (fun t => mem_image_of_mem _ (hL t)) hi
  let u := fun x => toUnit d (E x).re
  let H := fun t x => φ (Complex.mk (E x).re (interpolation (E x).im b t))
  have hh (t) (x) (hx : x ∈ φ '' D) := hb.slide (E x) (h.mem hx) t
  have hu : ContinuousOn u (φ '' D) :=
    (continuous_toUnit d).comp_continuousOn (Complex.continuous_re.comp_continuousOn h.reverse)
  have he (x) (hx : x ∈ φ '' D) (y) (hy : y ∈ φ '' D) : (E x).re = (E y).re ↔ u x = u y :=
    ((toUnit_mono hd).injOn.eq_iff (hb.bound _ (h.mem hx)) (hb.bound _ (h.mem hy))).symm
  have hH : ContinuousOn (Function.uncurry H) (univ ×ˢ (φ '' D)) := by
    have hc : ContinuousOn (fun p : unitInterval × X => (p.1, E p.2)) (univ ×ˢ (φ '' D)) :=
      continuousOn_fst.prodMk (h.reverse.comp continuousOn_snd (fun _ h' => h'.2))
    have h' : Continuous (fun p : unitInterval × ℂ =>
        Complex.mk p.2.re (interpolation p.2.im b p.1)) :=
      continuous_complex_mk (by fun_prop) (by unfold interpolation; fun_prop)
    exact h.continuous.comp (h'.comp_continuousOn hc) (fun p hp => hh p.1 p.2 hp.2)
  have hc := calibrated_of_projection hF a u H (Subset.rfl) hr hu he hH
    (fun x hx => by simp [H, interpolation, h.right_inv hx])
    (fun x hx => by rw [ha]; simp [u, H, L, interpolation, from_toUnit hd (hb.bound _ (h.mem hx))])
    (fun t x hx => ⟨mem_image_of_mem _ (hh t x hx), by simp only [H, h.inverse (hh t x hx)]⟩)
  refine ⟨Measured.profile hF a hd, hc.congr ?_⟩
  intro x _ y _
  simp only [Measured.profile, Function.comp_apply, u, sub_sub_sub_cancel_right]


end LowDimensionalTopology.Geometry.Teichmuller.Measured
