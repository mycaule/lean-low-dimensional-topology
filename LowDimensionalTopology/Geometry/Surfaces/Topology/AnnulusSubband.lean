/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.NestedAnnulusAmbientTwist

/-! A compact core circle has a smaller closed annular band inside every
open neighbourhood. The smaller band retains the actual core trace and
has an open annular interior in the unchanged ambient space. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped unitInterval

namespace LowDimensionalTopology.Geometry.Surfaces

/-- The affine inclusion of a closed height subinterval in the cylinder. -/
def annulusSubband (c d : I) : C(Circle × I, Circle × I) :=
  ⟨fun p => (p.1, Icc.convexComb c d p.2), by
    apply Continuous.prodMk continuous_fst
    unfold Icc.convexComb
    fun_prop⟩

@[simp] theorem annulusSubband_height (c d : I) (p : Circle × I) :
    ((annulusSubband c d p).2 : ℝ) = (1 - (p.2 : ℝ)) * (c : ℝ) + (p.2 : ℝ) * (d : ℝ) := rfl

theorem annulusSubband_isClosedEmbedding (c d : I) (hcd : c < d) :
    Topology.IsClosedEmbedding (annulusSubband c d) := by
  apply (annulusSubband c d).continuous.isClosedEmbedding
  intro p q hpq
  have hs := congrArg Prod.fst hpq
  change p.1 = q.1 at hs
  have ht := congrArg (fun p : Circle × I => (p.2 : ℝ)) hpq
  simp only [annulusSubband_height] at ht
  apply Prod.ext hs
  apply Subtype.ext
  change (c : ℝ) < (d : ℝ) at hcd
  nlinarith

/-- Every intermediate height has its actual parameter in the smaller band. -/
theorem annulusSubband_exists_parameter (c d : I) (hcd : c < d) (a : I)
    (hca : c ≤ a) (had : a ≤ d) :
    ∃ u : I, (u : ℝ) = ((a : ℝ) - (c : ℝ)) / ((d : ℝ) - (c : ℝ)) ∧
      ∀ s : Circle, annulusSubband c d (s, u) = (s, a) := by
  let u := iccHomeoI (c : ℝ) (d : ℝ) hcd ⟨(a : ℝ), hca, had⟩
  have hu : (u : ℝ) = ((a : ℝ) - (c : ℝ)) / ((d : ℝ) - (c : ℝ)) :=
    iccHomeoI_apply_coe _ _ _ _
  refine ⟨u, hu, ?_⟩
  intro s
  apply Prod.ext
  · rfl
  apply Subtype.ext
  rw [annulusSubband_height, hu]
  have hd : (d : ℝ) - (c : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hcd)
  field_simp [hd]
  ring

theorem annulusSubband_image_interior (c d : I) (hcd : c < d) :
    annulusSubband c d '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} =
      {p : Circle × I | (c : ℝ) < (p.2 : ℝ) ∧ (p.2 : ℝ) < (d : ℝ)} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    simp only [mem_ofPred_eq, annulusSubband_height]
    change (c : ℝ) < (d : ℝ) at hcd
    constructor <;> nlinarith [hq.1, hq.2]
  · intro hp
    obtain ⟨u, hu, hmap⟩ := annulusSubband_exists_parameter c d hcd p.2 hp.1.le hp.2.le
    refine ⟨(p.1, u), ?_, hmap p.1⟩
    rw [mem_ofPred_eq, hu]
    change (c : ℝ) < (d : ℝ) at hcd
    exact ⟨div_pos (sub_pos.mpr hp.1) (sub_pos.mpr hcd),
      (div_lt_one (sub_pos.mpr hcd)).mpr (by linarith [hp.2])⟩

/-- An open subregion of the embedded open annulus is ambient open. -/
theorem isOpen_image_annulus_subregion
    {X : Type} [TopologicalSpace X]
    (A : Circle × I → X) (hA : Topology.IsClosedEmbedding A)
    (hAo : IsOpen (A '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (U : Set (Circle × I)) (hU : IsOpen U)
    (hsub : U ⊆ {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}) :
    IsOpen (A '' U) := by
  have heq : A '' U = (A '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}) ∩
      (A '' Uᶜ)ᶜ := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨p, hsub hp, rfl⟩, ?_⟩
      rintro ⟨q, hq, heq⟩
      exact hq (hA.injective heq ▸ hp)
    · rintro ⟨⟨p, hp, rfl⟩, hn⟩
      refine ⟨p, ?_, rfl⟩
      by_contra h
      exact hn ⟨p, h, rfl⟩
  rw [heq]
  exact hAo.inter (hA.isClosedMap _ hU.isClosed_compl).isOpen_compl

theorem annulusSubband_open_interior
    {X : Type} [TopologicalSpace X]
    (A : Circle × I → X) (hA : Topology.IsClosedEmbedding A)
    (hAo : IsOpen (A '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
    (c d : I) (h0c : 0 < (c : ℝ)) (hcd : c < d) (hd1 : (d : ℝ) < 1) :
    IsOpen ((A ∘ annulusSubband c d) ''
      {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}) := by
  rw [image_comp, annulusSubband_image_interior c d hcd]
  apply isOpen_image_annulus_subregion A hA hAo
  · exact (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  · intro p hp
    exact ⟨h0c.trans hp.1, hp.2.trans hd1⟩

/-- Every neighbourhood of an interior height contains a closed interval
whose two endpoints lie strictly on the two sides of that height. -/
theorem exists_unitInterval_closed_band_in_nhds (a : I)
    (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1) {V : Set I} (hV : V ∈ 𝓝 a) :
    ∃ c d : I, 0 < (c : ℝ) ∧ c < a ∧ a < d ∧ (d : ℝ) < 1 ∧ Icc c d ⊆ V := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  let δ := min (ε / 2) (min (a : ℝ) (1 - (a : ℝ)) / 2)
  have hd : 0 < δ := lt_min (by positivity)
    (div_pos (lt_min ha.1 (sub_pos.mpr ha.2)) (by norm_num))
  have hdε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hda : δ ≤ (a : ℝ) / 2 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hd1 : δ ≤ (1 - (a : ℝ)) / 2 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  let c : I := ⟨(a : ℝ) - δ, by constructor <;> linarith [a.property.1, a.property.2]⟩
  let d : I := ⟨(a : ℝ) + δ, by constructor <;> linarith [a.property.1, a.property.2]⟩
  refine ⟨c, d, ?_, ?_, ?_, ?_, ?_⟩
  · change 0 < (a : ℝ) - δ
    linarith
  · change (a : ℝ) - δ < (a : ℝ)
    linarith
  · change (a : ℝ) < (a : ℝ) + δ
    linarith
  · change (a : ℝ) + δ < 1
    linarith
  · intro u hu
    apply hball
    change |(u : ℝ) - (a : ℝ)| < ε
    apply lt_of_le_of_lt _ hdε
    rw [abs_le]
    change (a : ℝ) - δ ≤ (u : ℝ) ∧ (u : ℝ) ≤ (a : ℝ) + δ at hu
    constructor <;> linarith [hu.1, hu.2]

/-- A smaller actual annulus around a compact core fits inside any
specified ambient open neighbourhood of that core. -/
theorem exists_annulus_subband_in_open
    {X : Type} [TopologicalSpace X]
    (A : Circle × I → X) (hA : Topology.IsClosedEmbedding A)
    (a : I) (ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
    (W : Set X) (hW : IsOpen W) (hcore : range (fun s => A (s, a)) ⊆ W) :
    ∃ c d : I, 0 < (c : ℝ) ∧ c < a ∧ a < d ∧ (d : ℝ) < 1 ∧
      range (A ∘ annulusSubband c d) ⊆ W := by
  have hprod : (univ : Set Circle) ×ˢ ({a} : Set I) ⊆ A ⁻¹' W := by
    rintro ⟨s, u⟩ ⟨_, hu⟩
    have hu' : u = a := hu
    subst u
    exact hcore (mem_range_self s)
  obtain ⟨U, V, _hU, hV, hCU, haV, hUV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (hW.preimage hA.continuous) hprod
  obtain ⟨c, d, h0c, hca, had, hd1, hcdV⟩ :=
    exists_unitInterval_closed_band_in_nhds a ha (hV.mem_nhds (haV (mem_singleton a)))
  refine ⟨c, d, h0c, hca, had, hd1, ?_⟩
  rintro _ ⟨p, rfl⟩
  apply hUV
  refine ⟨hCU (mem_univ p.1), hcdV ?_⟩
  change (c : ℝ) ≤ ((annulusSubband c d p).2 : ℝ) ∧
    ((annulusSubband c d p).2 : ℝ) ≤ (d : ℝ)
  rw [annulusSubband_height]
  change (c : ℝ) < (a : ℝ) at hca
  change (a : ℝ) < (d : ℝ) at had
  constructor <;> nlinarith [p.2.property.1, p.2.property.2]

end LowDimensionalTopology.Geometry.Surfaces
