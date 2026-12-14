module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter04.AnalyticZeroLines
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter04.CategoryProduct
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-! # First-category slices on the pencil through a point (`lem:FH-category-slices`) -/

@[expose] public section
noncomputable section

open Filter Function Set
open scoped OnePoint

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.CategorySlices

open AnalyticZeroLines

local notation "Plane" => ℝ × ℝ

/-- Finite directions use slope `Δy / Δx`. Infinity is the vertical line. -/
def pencilLine (a : Plane) (d : OnePoint ℝ) : AffineLine :=
  d.elim (.inl a.1) (fun m => .inr (m, a.2 - m * a.1))

theorem pencilLine_injective (a : Plane) : Injective (pencilLine a) := by
  intro d e h
  induction d using OnePoint.rec with
  | infty =>
    induction e using OnePoint.rec with
    | infty => rfl
    | coe n => cases (show Sum.inl a.1 = Sum.inr (n, a.2 - n * a.1) from h)
  | coe m =>
    induction e using OnePoint.rec with
    | infty => cases (show Sum.inr (m, a.2 - m * a.1) = Sum.inl a.1 from h)
    | coe n => exact congrArg (fun x : ℝ => (x : OnePoint ℝ)) (congrArg Prod.fst (Sum.inr.inj h))

theorem center_mem_pencilLine (a : Plane) (d : OnePoint ℝ) : a ∈ range (linePoint (pencilLine a d)) := by
  induction d using OnePoint.rec with
  | infty => exact ⟨a.2, Prod.ext rfl rfl⟩
  | coe m =>
    refine ⟨a.1, Prod.ext rfl ?_⟩
    change m * a.1 + (a.2 - m * a.1) = a.2
    ring

theorem range_pencilLine (a : Plane) : range (pencilLine a) = {l | a ∈ range (linePoint l)} := by
  ext l
  constructor
  · rintro ⟨d, rfl⟩
    exact center_mem_pencilLine a d
  · cases l with
    | inl c =>
      rintro ⟨t, ht⟩
      have hc : c = a.1 := congrArg Prod.fst ht
      exact ⟨∞, congrArg Sum.inl hc.symm⟩
    | inr v =>
      rintro ⟨t, ht⟩
      have hx : t = a.1 := congrArg Prod.fst ht
      have hy : v.1 * t + v.2 = a.2 := congrArg Prod.snd ht
      rw [hx] at hy
      refine ⟨(v.1 : OnePoint ℝ), congrArg Sum.inr (Prod.ext rfl ?_)⟩
      change a.2 - v.1 * a.1 = v.2
      rw [← hy]
      ring

private abbrev Radial (a : Plane) := ↥({t : ℝ | t ≠ a.1} : Set ℝ)
private abbrev Strip (a : Plane) := ↥({p : Plane | p.1 ≠ a.1} : Set Plane)

private def offVertical (a : Plane) : (ℝ × Radial a) ≃ₜ Strip a where
  toFun z := ⟨(z.2.1, z.1 * (z.2.1 - a.1) + a.2), z.2.2⟩
  invFun p := ((p.1.2 - a.2) / (p.1.1 - a.1), ⟨p.1.1, p.2⟩)
  left_inv := by
    rintro ⟨m, ⟨t, ht⟩⟩
    refine Prod.ext ?_ rfl
    change (m * (t - a.1) + a.2 - a.2) / (t - a.1) = m
    apply (div_eq_iff (sub_ne_zero.mpr ht)).mpr
    ring
  right_inv := by
    rintro ⟨⟨x, y⟩, hxy⟩
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change (y - a.2) / (x - a.1) * (x - a.1) + a.2 = y
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hxy), sub_add_cancel]
  continuous_toFun := by
    have ht : Continuous (fun z : ℝ × Radial a => z.2.1) := continuous_subtype_val.comp continuous_snd
    exact (ht.prodMk ((continuous_fst.mul (ht.sub continuous_const)).add continuous_const)).subtype_mk
      (fun z => z.2.2)
  continuous_invFun := by
    have hx : Continuous (fun p : Strip a => p.1.1) := continuous_fst.comp continuous_subtype_val
    have hy : Continuous (fun p : Strip a => p.1.2) := continuous_snd.comp continuous_subtype_val
    exact ((hy.sub continuous_const).div (hx.sub continuous_const)
      (fun p => sub_ne_zero.mpr p.2)).prodMk (hx.subtype_mk fun p => p.2)

private theorem real_singleton_meagre (t : ℝ) : IsMeagre ({t} : Set ℝ) :=
  residual_of_dense_open isOpen_compl_singleton (dense_compl_singleton t)

private theorem real_countable_meagre {s : Set ℝ} (hs : s.Countable) : IsMeagre s := by
  refine (isMeagre_biUnion hs (f := fun t => ({t} : Set ℝ)) (fun t _ => real_singleton_meagre t)).mono ?_
  exact fun t ht => mem_iUnion₂.mpr ⟨t, ht, rfl⟩

private theorem eventually_direction {p : OnePoint ℝ → Prop}
    (h : ∀ᶠ m : ℝ in residual ℝ, p m) : ∀ᶠ d in residual (OnePoint ℝ), p d := by
  let S : Set ℝ := {m | p m}
  have hb : IsMeagre Sᶜ := by
    rw [IsMeagre, compl_compl]
    exact h
  have him : IsMeagre (((↑) : ℝ → OnePoint ℝ) '' Sᶜ) :=
    OnePoint.isOpenEmbedding_coe.isInducing.isMeagre_image hb
  have hr : range ((↑) : ℝ → OnePoint ℝ) ∈ residual (OnePoint ℝ) :=
    residual_of_dense_open OnePoint.isOpen_range_coe OnePoint.denseRange_coe
  filter_upwards [hr, (show (((↑) : ℝ → OnePoint ℝ) '' Sᶜ)ᶜ ∈ residual (OnePoint ℝ) from him)]
    with d hd hgood
  obtain ⟨m, rfl⟩ := hd
  by_contra hm
  exact hgood ⟨m, hm, rfl⟩

theorem meagre_line_sections {U X : Set Plane}
    (hX : (Subtype.val : U → Plane) ⁻¹' X ∈ residual U) (a : Plane) :
    ∀ᶠ d in residual (OnePoint ℝ), IsMeagre (linePoint (pencilLine a d) ⁻¹' (U \ X)) := by
  let Y : Set U := ((Subtype.val : U → Plane) ⁻¹' X)ᶜ
  have hY : IsMeagre Y := by
    simpa only [Y, IsMeagre, compl_compl] using hX
  have him : IsMeagre ((Subtype.val : U → Plane) '' Y) :=
    (Topology.IsInducing.subtypeVal (t := U)).isMeagre_image hY
  have hsub : U \ X ⊆ (Subtype.val : U → Plane) '' Y := by
    intro p hp
    exact ⟨⟨p, hp.1⟩, hp.2, rfl⟩
  have hbad : IsMeagre (U \ X) := him.mono hsub
  let σ (z : ℝ × Radial a) : Plane := (offVertical a z).1
  have ho : IsOpen {p : Plane | p.1 ≠ a.1} := isOpen_compl_singleton.preimage continuous_fst
  have hσo : IsOpenMap σ := ho.isOpenEmbedding_subtypeVal.isOpenMap.comp (offVertical a).isOpenMap
  have hσc : Continuous σ := continuous_subtype_val.comp (offVertical a).continuous
  have hs := meagre_sections (IsMeagre.preimage_of_isOpenMap hσc hσo hbad)
  apply eventually_direction
  filter_upwards [hs] with m hm
  let bad := Prod.mk m ⁻¹' (σ ⁻¹' (U \ X))
  have him' : IsMeagre ((Subtype.val : Radial a → ℝ) '' bad) :=
    (Topology.IsInducing.subtypeVal (t := {t : ℝ | t ≠ a.1})).isMeagre_image hm
  refine (him'.union (real_singleton_meagre a.1)).mono ?_
  intro t ht
  by_cases he : t = a.1
  · exact Or.inr he
  · refine Or.inl ⟨⟨t, he⟩, ?_, rfl⟩
    change σ (m, ⟨t, he⟩) ∈ U \ X
    have hpoint : σ (m, ⟨t, he⟩) = linePoint (pencilLine a (m : OnePoint ℝ)) t := by
      refine Prod.ext rfl ?_
      change m * (t - a.1) + a.2 = m * t + (a.2 - m * a.1)
      ring
    rwa [hpoint]

private theorem linePoint_injective (l : AffineLine) : Injective (linePoint l) := by
  cases l with
  | inl c => exact fun _ _ h => congrArg Prod.snd h
  | inr v => exact fun _ _ h => congrArg Prod.fst h

private theorem linePoint_continuous (l : AffineLine) : Continuous (linePoint l) := by
  cases l with
  | inl c => exact continuous_const.prodMk continuous_id
  | inr v => exact continuous_id.prodMk ((continuous_const.mul continuous_id).add continuous_const)

theorem residual_uncountable_line_intervals {U X : Set Plane}
    (hX : (Subtype.val : U → Plane) ⁻¹' X ∈ residual U) (a : Plane) :
    ∀ᶠ d in residual (OnePoint ℝ), ∀ J : Set ℝ, IsOpen J → J.Nonempty →
      J ⊆ linePoint (pencilLine a d) ⁻¹' U → ¬ ((linePoint (pencilLine a d) '' J) ∩ X).Countable := by
  filter_upwards [meagre_line_sections hX a] with d hbad
  intro J hJ hn hJU hc
  let l := pencilLine a d
  have hcount := hc.preimage (linePoint_injective l)
  apply not_isMeagre_of_isOpen hJ hn
  refine ((real_countable_meagre hcount).union hbad).mono ?_
  intro t ht
  by_cases hx : linePoint l t ∈ X
  · exact Or.inl ⟨⟨t, ht, rfl⟩, hx⟩
  · exact Or.inr ⟨hJU ht, hx⟩

theorem category_slices {U X : Set Plane} (hU : IsOpen U)
    (hX : (Subtype.val : U → Plane) ⁻¹' X ∈ residual U) {a : Plane} (ha : a ∈ U) :
    ∀ᶠ d in residual (OnePoint ℝ), ¬ (range (linePoint (pencilLine a d)) ∩ (U ∩ X)).Countable := by
  filter_upwards [residual_uncountable_line_intervals hX a] with d hd
  let l := pencilLine a d
  let J := linePoint l ⁻¹' U
  have hj : IsOpen J := hU.preimage (linePoint_continuous l)
  obtain ⟨t, ht⟩ := center_mem_pencilLine a d
  have hn : J.Nonempty := ⟨t, by change linePoint (pencilLine a d) t ∈ U; rwa [ht]⟩
  intro hc
  apply hd J hj hn (Subset.rfl)
  apply hc.mono
  rintro p ⟨⟨r, hr, rfl⟩, hx⟩
  exact ⟨mem_range_self r, hr, hx⟩

theorem uncountable_lines_of_residual_directions {a : Plane} {S : Set AffineLine}
    (h : ∀ᶠ d in residual (OnePoint ℝ), pencilLine a d ∈ S) : ¬ S.Countable := by
  intro hc
  let g (m : ℝ) := pencilLine a (m : OnePoint ℝ)
  have hg : Injective g := (pencilLine_injective a).comp OnePoint.coe_injective
  have hm : IsMeagre (g ⁻¹' S) := real_countable_meagre (hc.preimage hg)
  have hreal : g ⁻¹' S ∈ residual ℝ :=
    (tendsto_residual_of_isOpenMap (f := ((↑) : ℝ → OnePoint ℝ))
      OnePoint.continuous_coe OnePoint.isOpenMap_coe).eventually h
  have hc' : (g ⁻¹' S)ᶜ ∈ residual ℝ := hm
  have he : (∅ : Set ℝ) ∈ residual ℝ := by
    simpa only [inter_compl_self] using inter_mem hreal hc'
  exact (dense_of_mem_residual he).nonempty.ne_empty rfl

end LowDimensionalTopology.Geometry.GeodesicRigidity.CategorySlices
