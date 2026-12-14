/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.FoliationAtlasHomeomorph
public import LowDimensionalTopology.Geometry.Auxiliary.Analysis.AffineIntervalParameters

/-! A positive nonatomic finite arc measure determines a continuous length coordinate. -/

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

/-- All mass calculations refer to an actual transverse arc. -/
def mass (F : SingularMeasuredFoliation R) (a : F.atlas.TransverseArc) : ℝ :=
  (F.transverse.measure a).real univ

def coordinate (F : SingularMeasuredFoliation R) (a : F.atlas.TransverseArc)
    (t : unitInterval) : ℝ := (F.transverse.measure a).real (Iic t)

theorem continuous_coordinate (hF : F.IsNondegenerate) (a : F.atlas.TransverseArc) :
    Continuous (coordinate F a) := by
  let μ := F.transverse.measure a
  let : IsFiniteMeasure μ := ⟨F.transverse.finite a⟩
  let g := fun t : unitInterval => (Iic t).indicator (1 : unitInterval → ℝ)
  have he : coordinate F a = fun t => ∫ x, g t x ∂μ :=
    funext fun _ => (integral_indicator_one measurableSet_Iic).symm
  rw [he, continuous_iff_continuousAt]
  intro t
  refine tendsto_integral_filter_of_dominated_convergence (F := g) (f := g t) (fun _ => 1)
    (.of_forall fun _ => aestronglyMeasurable_const.indicator measurableSet_Iic)
    (.of_forall fun u => ae_of_all _ fun x => ?_) (integrable_const _) ?_
  · by_cases hx : x ∈ Iic u <;> simp [g, hx]
  · have hne : ∀ᵐ x ∂μ, x ≠ t := by
      rw [ae_iff]
      simpa using (hF a).1 t
    filter_upwards [hne] with x hx
    refine tendsto_const_nhds.congr' ?_
    rcases lt_or_gt_of_ne hx with h | h
    · filter_upwards [lt_mem_nhds h] with y hy
      simp [g, mem_Iic.mpr h.le, mem_Iic.mpr (le_of_lt (show x < y from hy))]
    · filter_upwards [gt_mem_nhds h] with y hy
      simp [g, mem_Iic, h.not_ge, (show y < x from hy).not_ge]

theorem coordinate_sub (hF : F.IsNondegenerate) (a : F.atlas.TransverseArc)
    {s t : unitInterval} (h : s ≤ t) :
    coordinate F a t - coordinate F a s = (F.transverse.measure a).real (Icc s t) := by
  let μ := F.transverse.measure a
  let : IsFiniteMeasure μ := ⟨F.transverse.finite a⟩
  change μ.real (Iic t) - μ.real (Iic s) = μ.real (Icc s t)
  rw [← measureReal_sdiff (Iic_subset_Iic.mpr h) measurableSet_Iic, show Iic t \ Iic s = Ioc s t by
    ext z; simp [and_comm]]
  refine measureReal_eq_measureReal_of_null_sdiff Ioc_subset_Icc_self ?_
  have hsub : Icc s t \ Ioc s t ⊆ {s} := by
    intro x hx
    exact le_antisymm (le_of_not_gt fun h' => hx.2 ⟨h', hx.1.2⟩) hx.1.1
  rw [measureReal_def, measure_mono_null hsub ((hF a).1 s), ENNReal.toReal_zero]

theorem strictMono_coordinate (hF : F.IsNondegenerate) (a : F.atlas.TransverseArc) :
    StrictMono (coordinate F a) := by
  intro s t h
  rw [← sub_pos, coordinate_sub hF a h.le]
  exact ENNReal.toReal_pos ((hF a).2 _ isOpen_Ioo (nonempty_Ioo.mpr h) |>.trans_le
    (measure_mono Ioo_subset_Icc_self)).ne'
      ((measure_mono (subset_univ _)).trans_lt (F.transverse.finite a)).ne


def interpolation (x y : ℝ) (t : unitInterval) : ℝ := (1 - (t : ℝ)) * x + (t : ℝ) * y

theorem interpolation_mem {x y a b : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (t : unitInterval) : interpolation x y t ∈ Icc a b :=
  convex_Icc a b hx hy (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

def param (s t : unitInterval) : C(unitInterval, unitInterval) where
  toFun u := ⟨interpolation s t u, interpolation_mem s.property t.property u⟩
  continuous_toFun := by unfold interpolation; fun_prop

theorem exists_subarc (a : F.atlas.TransverseArc) (s t : unitInterval) (hst : s < t) :
    ∃ b : F.atlas.TransverseArc, ∀ u, b.curve u = a.curve (param s t u) := by
  let σ := param s t
  have hσ := Auxiliary.affineIntervalParameter_strictMono s t hst σ (fun _ => rfl)
  let c := a.curve.comp σ
  have he : IsEmbedding c := a.isEmbedding.comp
    (σ.continuous.isClosedEmbedding hσ.injective |>.isEmbedding)
  refine ⟨⟨c, he, fun u => a.regular (σ u), ?_⟩, fun _ => rfl⟩
  intro u
  obtain ⟨e, he', J, ho, hu, hmem, hm⟩ := a.crosses (σ u)
  refine ⟨e, he', σ ⁻¹' J, ho.preimage σ.continuous, hu, fun _ h => hmem _ h, ?_⟩
  exact hm.imp (fun h _ hx _ hy hxy => h hx hy (hσ hxy))
    (fun h _ hx _ hy hxy => h hx hy (hσ hxy))

theorem mass_eq_of_range (a b : F.atlas.TransverseArc)
    (h : range a.curve = range b.curve) : mass F a = mass F b := by
  let e := a.isEmbedding.toHomeomorph
  let d := b.isEmbedding.toHomeomorph
  let ρ := e.trans ((Homeomorph.setCongr h).trans d.symm)
  have heq (u) : a.curve u = b.curve (ρ u) :=
    (congrArg Subtype.val (d.apply_symm_apply (Homeomorph.setCongr h (e u)))).symm
  have hm := congrArg (fun μ : Measure unitInterval => μ univ)
    (F.transverse.reparametrize b a ρ heq)
  simp only [Measure.map_apply ρ.continuous.measurable MeasurableSet.univ, preimage_univ] at hm
  exact congrArg ENNReal.toReal hm

theorem mass_parameter_range (hF : F.IsNondegenerate) (a b : F.atlas.TransverseArc)
    {s t : unitInterval} (hst : s < t) (h : range b.curve = a.curve '' Icc s t) :
    mass F b = coordinate F a t - coordinate F a s := by
  obtain ⟨c, hc⟩ := exists_subarc (F := F) a s t hst
  have hi : range b.curve = range c.curve := by
    rw [h, show (c.curve : unitInterval → X) = a.curve ∘ (param s t) from funext hc,
      Set.range_comp, Auxiliary.affineIntervalParameter_range s t hst (param s t) (fun _ => rfl)]
  rw [mass_eq_of_range b c hi, coordinate_sub hF a hst.le]
  have hm := congrArg (fun μ : Measure unitInterval => μ univ)
    (F.transverse.subarc a c s t hst (param s t) (fun _ => rfl) hc)
  simp only [Measure.map_apply (param s t).continuous.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter] at hm
  exact congrArg ENNReal.toReal hm

theorem mass_of_parameter (hF : F.IsNondegenerate) (a b : F.atlas.TransverseArc)
    (r : unitInterval → unitInterval) (hr : Continuous r) (hi : Function.Injective r)
    (he : ∀ t, b.curve t = a.curve (r t)) :
    mass F b = |coordinate F a (r 1) - coordinate F a (r 0)| := by
  have hb : range b.curve = a.curve '' range r := by
    rw [show (b.curve : unitInterval → X) = a.curve ∘ r from funext he, Set.range_comp]
  have h01 : (0 : unitInterval) ≤ 1 := zero_le_one
  have him : r '' Icc 0 1 = range r := by rw [← unitInterval.univ_eq_Icc, image_univ]
  rcases hr.continuousOn.strictMonoOn_of_injOn_Icc' h01 hi.injOn with hm | hm
  · have h := hm (left_mem_Icc.mpr h01) (right_mem_Icc.mpr h01)
      (show (0 : unitInterval) < 1 from zero_lt_one)
    rw [abs_of_pos (sub_pos.mpr (strictMono_coordinate hF a h))]
    refine mass_parameter_range hF a b h ?_
    rw [hb, ← him, hr.continuousOn.image_Icc_of_monotoneOn h01 hm.monotoneOn]
  · have h := hm (left_mem_Icc.mpr h01) (right_mem_Icc.mpr h01)
      (show (0 : unitInterval) < 1 from zero_lt_one)
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (strictMono_coordinate hF a h))]
    refine mass_parameter_range hF a b h ?_
    rw [hb, ← him, hr.continuousOn.image_Icc_of_antitoneOn h01 hm.antitoneOn]

theorem mass_image {f : X ≃ₜ X} {c : ℝ} (hf : IsMeasuredFoliationHomothety F f c)
    (a b : F.atlas.TransverseArc) (he : ∀ t, b.curve t = f (a.curve t)) :
    mass F b = c * mass F a := by
  simp only [mass, measureReal_def, hf.2.2.2.2.2 a b he, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hf.1.le]

end LowDimensionalTopology.Geometry.Teichmuller.Measured
