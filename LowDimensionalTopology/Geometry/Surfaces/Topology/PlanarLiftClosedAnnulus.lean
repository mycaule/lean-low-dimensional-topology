/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.AnnulusSubband
public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.PlanarSchoenflies
public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.GeodesicLift

/-! Jordan collars obtained by shrinking inside a planar covering chart.
We use the relative Schoenflies and exponential polar homeomorphisms from
Google DeepMind's formal-papers (PaperLib, PlanarSchoenflies and GeodesicLift). -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
namespace LowDimensionalTopology.Geometry.Surfaces

open scoped unitInterval
open TopologicalSpace Metric

private theorem planar_unit_band :
    ∃ A : Circle × I → ℂ, IsClosedEmbedding A ∧
      IsOpen (A '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}) ∧
      ∃ a : I, (0 < (a : ℝ) ∧ (a : ℝ) < 1) ∧ ∀ z : Circle, A (z, a) = z := by
  let F : Circle × ℝ → ℂ := Subtype.val ∘ polarCylinderHomeo
  have hF : IsOpenEmbedding F :=
    (isOpen_ne_fun continuous_id continuous_const).isOpenEmbedding_subtypeVal.comp
      polarCylinderHomeo.isOpenEmbedding
  let E := (Homeomorph.refl Circle).prodCongr (Homeomorph.addRight (-(1/2) : ℝ))
  let B : Circle × I → Circle × ℝ := Prod.map id Subtype.val
  have hB : Continuous B := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hBi : Function.Injective B := by
    intro x y h
    exact Prod.ext (congrArg (@Prod.fst Circle ℝ) h) (Subtype.ext (congrArg (@Prod.snd Circle ℝ) h))
  let a : I := ⟨1/2, by constructor <;> norm_num⟩
  refine ⟨F ∘ E ∘ B, (hF.continuous.comp (E.continuous.comp hB)).isClosedEmbedding
    (hF.injective.comp (E.injective.comp hBi)), ?_, a, by constructor <;> norm_num [a], ?_⟩
  · rw [image_comp, image_comp E B]
    apply hF.isOpenMap
    apply E.isOpenMap
    have h : B '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} =
        Prod.snd ⁻¹' (Ioo (0 : ℝ) 1) := by
      ext ⟨z, t⟩
      constructor
      · rintro ⟨⟨w, u⟩, hu, h⟩
        rw [← h]
        exact hu
      · rintro ⟨h₁, h₂⟩
        exact ⟨(z, ⟨t, h₁.le, h₂.le⟩), ⟨h₁, h₂⟩, rfl⟩
    rw [h]
    exact isOpen_Ioo.preimage continuous_snd
  · intro z
    change Real.exp ((1/2 : ℝ) + -(1/2)) • (z : ℂ) = (z : ℂ)
    simp

private theorem planar_jordan_band (u : Circle → ℂ) (hu : IsEmbedding u) :
    ∃ A : Circle × I → ℂ, IsClosedEmbedding A ∧
      IsOpen (A '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}) ∧
      ∃ a : I, (0 < (a : ℝ) ∧ (a : ℝ) < 1) ∧ ∀ z : Circle, A (z, a) = u z := by
  obtain ⟨E, he, _⟩ := TauCeti.exists_homeomorph_complex_filledHull_of_boundary
    (TauCeti.isJordanCurve_iff.mpr ⟨hu.toHomeomorph.symm⟩) hu.toHomeomorph
  obtain ⟨A, hA, ho, a, ha, hcore⟩ := planar_unit_band
  refine ⟨E ∘ A, E.isClosedEmbedding.comp hA, ?_, a, ha, fun z => ?_⟩
  · rw [image_comp]
    exact E.isOpenMap _ ho
  · rw [Function.comp_apply, hcore]
    exact he z

/-- An embedded circle which lifts to a planar local homeomorphism has a
closed annulus, with exactly the prescribed parametrization at its core.
Only the compact core has to project injectively. -/
theorem exists_closed_annulus_of_planar_lift
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    {c : Circle → X} (hc : IsEmbedding c)
    (p : Y → X) (hp : IsLocalHomeomorph p)
    (F : Y → ℂ) (hF : IsOpenEmbedding F)
    (u : Circle → Y) (hu : Continuous u) (heq : ∀ z, p (u z) = c z) :
    ∃ e : Circle × I → X, IsClosedEmbedding e ∧
      IsOpen (e '' {q : Circle × I | 0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1}) ∧
      ∃ t : I, (0 < (t : ℝ) ∧ (t : ℝ) < 1) ∧ ∀ z : Circle, e (z, t) = c z := by
  have hui : Function.Injective u := fun x y h =>
    hc.injective ((heq x).symm.trans ((congrArg p h).trans (heq y)))
  have hinj : InjOn p (range u) := by
    rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ h
    exact congrArg u (hc.injective ((heq z).symm.trans (h.trans (heq w))))
  obtain ⟨V, hV, hpV⟩ := hinj.exists_mem_nhdsSet (isCompact_range hu)
    (fun _ _ => hp.continuous.continuousAt) (by
      intro x _
      obtain ⟨E, hx, he⟩ := hp x
      exact ⟨E.source, E.open_source.mem_nhds hx, he.symm ▸ E.injOn⟩)
  obtain ⟨U, hU, huU, hUV⟩ := mem_nhdsSet_iff_exists.mp hV
  obtain ⟨A, hA, ho, a, ha, hcore⟩ := planar_jordan_band (F ∘ u)
    ((hF.continuous.comp hu).isClosedEmbedding (hF.injective.comp hui)).isEmbedding
  obtain ⟨b, d, hb, hba, had, hd, hsub⟩ :=
    exists_annulus_subband_in_open A hA a ha (F '' U) (hF.isOpenMap _ hU) (by
      rintro _ ⟨z, rfl⟩
      change A (z, a) ∈ F '' U
      rw [hcore]
      exact mem_image_of_mem F (huU (mem_range_self z)))
  let B := A ∘ annulusSubband b d
  have hbd := hba.trans had
  have hB := hA.comp (annulusSubband_isClosedEmbedding b d hbd)
  have hBo := annulusSubband_open_interior A hA ho b d hb hbd hd
  choose L hL hFL using fun x => hsub (mem_range_self (f := B) x)
  have hcomp : F ∘ L = B := funext hFL
  have hLc : Continuous L := hF.isEmbedding.continuous_iff.mpr (hcomp.symm ▸ hB.continuous)
  have hLi : Function.Injective L := fun x y h =>
    hB.injective ((hFL x).symm.trans ((congrArg F h).trans (hFL y)))
  have hLo : IsOpen (L '' {q : Circle × I | 0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1}) := by
    apply hF.isOpen_iff_image_isOpen.mpr
    rw [← image_comp, hcomp]
    exact hBo
  obtain ⟨t, ht, ht'⟩ := annulusSubband_exists_parameter b d hbd a hba.le had.le
  change (b : ℝ) < a at hba
  change (a : ℝ) < d at had
  refine ⟨p ∘ L, (hp.continuous.comp hLc).isClosedEmbedding (fun x y h =>
    hLi (hpV (hUV (hL x)) (hUV (hL y)) h)), ?_, t, ?_, fun z => ?_⟩
  · rw [image_comp]
    exact hp.isOpenMap _ hLo
  · rw [ht]
    exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  · rw [Function.comp_apply, ← heq]
    apply congrArg p
    apply hF.injective
    rw [hFL]
    change A (annulusSubband b d (z, t)) = F (u z)
    rw [ht', hcore]
    rfl


end LowDimensionalTopology.Geometry.Surfaces
