module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

open Set
open scoped Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

private theorem exists_small_outside_countable {r : ℝ} (hr : 0 < r) {s : Set ℝ}
    (hs : s.Countable) : ∃ z : ℝ, |z| < r ∧ z ∉ s := by
  have h : ¬ Ioo (-r) r ⊆ s := by
    intro hsub
    have hc : (Ioo (-r) r).Countable := hs.mono hsub
    have hle : r ≤ -r := Cardinal.Real.Ioo_countable_iff.mp hc
    linarith
  obtain ⟨z, hz, hzs⟩ := Set.not_subset.mp h
  exact ⟨z, abs_lt.mpr hz, hzs⟩

private theorem translated_preimage_countable {s : Set ℝ} (hs : s.Countable) (t : ℝ) :
    ((fun z : ℝ => t + z) ⁻¹' s).Countable :=
  hs.preimage (f := fun z : ℝ => t + z) fun _ _ h => add_left_cancel h

private theorem countable_subgroup_closure {G : Type*} [Group G] {s : Set G}
    (hs : s.Countable) : ((Subgroup.closure s : Subgroup G) : Set G).Countable := by
  let : Countable s := hs.to_subtype
  let : Countable (FreeGroup s) := inferInstanceAs (Countable (Quot _))
  rw [FreeGroup.closure_eq_range, MonoidHom.coe_range]
  exact Set.countable_range _

private theorem quotient_mul_iff_defect_mem {G : Type*} [CommGroup G] (K : Subgroup G)
    (x y z : G) : (z : G ⧸ K) = (x : G ⧸ K) * (y : G ⧸ K) ↔ z * x⁻¹ * y⁻¹ ∈ K := by
  rw [← QuotientGroup.mk_mul, QuotientGroup.eq_iff_div_mem, div_eq_mul_inv, mul_inv_rev,
    mul_comm y⁻¹ x⁻¹, ← mul_assoc]

private theorem local_mul_of_countable_bad_rows {G : Type*} [Group G] {r : ℝ}
    (hr : 0 < r) (β : ℝ → G)
    (hrows : ∀ t : ℝ, |t| < r → ∃ N : Set ℝ, N.Countable ∧
      ∀ y : ℝ, |y| < 2 * r → y ∉ N → β (t + y) = β t * β y)
    {x y : ℝ} (hx : |x| < r) (hy : |y| < r) (hxy : |x + y| < r) :
    β (x + y) = β x * β y := by
  obtain ⟨A, hA, hAeq⟩ := hrows (x + y) hxy
  obtain ⟨B, hB, hBeq⟩ := hrows y hy
  obtain ⟨D, hD, hDeq⟩ := hrows x hx
  obtain ⟨z, hz, hzbad⟩ := exists_small_outside_countable hr
    ((hA.union hB).union (translated_preimage_countable hD y))
  have hzA : z ∉ A := fun h => hzbad (Or.inl (Or.inl h))
  have hzB : z ∉ B := fun h => hzbad (Or.inl (Or.inr h))
  have hyzD : y + z ∉ D := fun h => hzbad (Or.inr h)
  have hz' : |z| < 2 * r := by linarith
  have hyz : |y + z| < 2 * r := by linarith [abs_add_le y z]
  exact mul_right_cancel (calc
    β (x + y) * β z = β ((x + y) + z) := (hAeq z hz' hzA).symm
    _ = β (x + (y + z)) := by rw [add_assoc]
    _ = β x * β (y + z) := hDeq (y + z) hyz hyzD
    _ = (β x * β y) * β z := by rw [hBeq z hz' hzB, mul_assoc])

theorem generic_defect_to_full_local_defect {G : Type*} [CommGroup G] {I : Set ℝ}
    (hI : I ∈ 𝓝 (0 : ℝ)) (α : I → G) (C : Subgroup G) (hC : (C : Set G).Countable)
    {E : Set I} (hE : E.Countable)
    (hgeneric : ∀ x : I, x ∉ E → ∃ N : Set ℝ, N.Countable ∧
      ∀ (y : I) (hxy : (x : ℝ) + (y : ℝ) ∈ I), (y : ℝ) ∉ N →
        α ⟨(x : ℝ) + (y : ℝ), hxy⟩ * (α x)⁻¹ * (α y)⁻¹ ∈ C) :
    ∃ r > 0, Ioo (-r) r ⊆ I ∧ ∃ K : Subgroup G, C ≤ K ∧ (K : Set G).Countable ∧
      ∀ (x y : I) (hxy : (x : ℝ) + (y : ℝ) ∈ I),
        (x : ℝ) ∈ Ioo (-r) r → (y : ℝ) ∈ Ioo (-r) r →
        (x : ℝ) + (y : ℝ) ∈ Ioo (-r) r →
        α ⟨(x : ℝ) + (y : ℝ), hxy⟩ * (α x)⁻¹ * (α y)⁻¹ ∈ K := by
  classical
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hI
  let r := ε / 4
  have hr : 0 < r := div_pos hε (by linarith)
  have hrε : 4 * r = ε := by
    dsimp [r]
    ring
  have inI (t : ℝ) (ht : |t| < 4 * r) : t ∈ I := by
    apply hball
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, hrε] using ht
  let a (t : ℝ) : G := if ht : t ∈ I then α ⟨t, ht⟩ else 1
  have ha (t : ℝ) (ht : t ∈ I) : a t = α ⟨t, ht⟩ := dite_eq_left ht
  let bad : Set ℝ := Subtype.val '' E
  have hbad : bad.Countable := hE.image Subtype.val
  have rowC (t : ℝ) (ht : t ∈ I) (hte : t ∉ bad) : ∃ N : Set ℝ, N.Countable ∧
      ∀ y : ℝ, y ∈ I → t + y ∈ I → y ∉ N → a (t + y) * (a t)⁻¹ * (a y)⁻¹ ∈ C := by
    have hgood : (⟨t, ht⟩ : I) ∉ E := fun h => hte ⟨⟨t, ht⟩, h, rfl⟩
    obtain ⟨N, hN, hrel⟩ := hgeneric ⟨t, ht⟩ hgood
    refine ⟨N, hN, ?_⟩
    intro y hy hty hyN
    rw [ha _ hty, ha _ ht, ha _ hy]
    exact hrel ⟨y, hy⟩ hty hyN
  have bases (t : ℝ) : ∃ s : ℝ, |s| < r ∧ s ∉ bad ∧ t + s ∉ bad := by
    obtain ⟨s, hs, hsb⟩ := exists_small_outside_countable hr
      (hbad.union (translated_preimage_countable hbad t))
    exact ⟨s, hs, fun h => hsb (Or.inl h), fun h => hsb (Or.inr h)⟩
  choose base hbase hbaseGood hsumGood using bases
  let d (t : ℝ) := a (t + base t) * (a t)⁻¹ * (a (base t))⁻¹
  let generators : Set G := (C : Set G) ∪ d '' (bad ∩ Ioo (-r) r)
  let K := Subgroup.closure generators
  have hCK : C ≤ K := fun _ hg => Subgroup.subset_closure (k := generators) (Or.inl hg)
  have hsmallBad : (bad ∩ Ioo (-r) r).Countable := hbad.mono inter_subset_left
  have hgenerators : generators.Countable := hC.union (hsmallBad.image d)
  have hK : (K : Set G).Countable := countable_subgroup_closure hgenerators
  let β (t : ℝ) : G ⧸ K := (a t : G ⧸ K)
  have law (t y : ℝ) : β (t + y) = β t * β y ↔ a (t + y) * (a t)⁻¹ * (a y)⁻¹ ∈ K :=
    quotient_mul_iff_defect_mem K (a t) (a y) (a (t + y))
  have rows (t : ℝ) (ht : |t| < r) : ∃ N : Set ℝ, N.Countable ∧
      ∀ y : ℝ, |y| < 2 * r → y ∉ N → β (t + y) = β t * β y := by
    by_cases htE : t ∈ bad
    · let s := base t
      have hs : |s| < r := hbase t
      have hts : |t + s| < 2 * r := by linarith [abs_add_le t s]
      obtain ⟨A, hA, hArel⟩ := rowC s (inI s (by linarith)) (hbaseGood t)
      obtain ⟨B, hB, hBrel⟩ := rowC (t + s) (inI _ (by linarith)) (hsumGood t)
      have hfix : β (t + s) = β t * β s := (law t s).mpr
        (Subgroup.subset_closure (show d t ∈ generators from
          Or.inr ⟨t, ⟨htE, abs_lt.mp ht⟩, rfl⟩))
      refine ⟨B ∪ ((fun y : ℝ => t + y) ⁻¹' A),
        hB.union (translated_preimage_countable hA t), ?_⟩
      intro y hy hn
      have hyB : y ∉ B := fun h => hn (Or.inl h)
      have htyA : t + y ∉ A := fun h => hn (Or.inr h)
      have hty : |t + y| < 3 * r := by linarith [abs_add_le t y]
      have hsum : |(t + s) + y| < 4 * r := by linarith [abs_add_le (t + s) y]
      have he : s + (t + y) = (t + s) + y := by ring
      have h1 := (law s (t + y)).mpr (hCK (hArel (t + y) (inI _ (by linarith))
        (inI _ (he.symm ▸ hsum)) htyA))
      have h2 := (law (t + s) y).mpr (hCK (hBrel y (inI _ (by linarith)) (inI _ hsum) hyB))
      rw [he, h2, hfix] at h1
      exact mul_left_cancel (calc
        β s * β (t + y) = (β t * β s) * β y := h1.symm
        _ = β s * (β t * β y) := by ac_rfl)
    · obtain ⟨A, hA, hArel⟩ := rowC t (inI _ (by linarith)) htE
      refine ⟨A, hA, ?_⟩
      intro y hy hyA
      exact (law t y).mpr (hCK (hArel y (inI _ (by linarith))
        (inI _ (by linarith [abs_add_le t y])) hyA))
  refine ⟨r, hr, fun t ht => inI t (by linarith [abs_lt.mpr ht]), K, hCK, hK, ?_⟩
  intro x y hxy hx hy hsum
  have h := (law (x : ℝ) (y : ℝ)).mp (local_mul_of_countable_bad_rows hr β rows
    (abs_lt.mpr hx) (abs_lt.mpr hy) (abs_lt.mpr hsum))
  simpa only [ha _ hxy, ha _ x.property, ha _ y.property] using h

end LowDimensionalTopology.Geometry.GeodesicRigidity
