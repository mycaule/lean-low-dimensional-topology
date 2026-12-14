/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors

The least-positive-translation argument is adapted from The PaperLib
contributors, PaperLib/Topology/SurfaceMappingClass/HyperbolicAxis.lean,
google-deepmind/formal-papers commit e40841e338ca701766205118b02a9f4339ceef94
(Apache 2.0). Here it applies to the actual specified free discrete group,
without identifying the two different standard surface models.
-/
module

public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.HyperbolicAxis
public import LowDimensionalTopology.External.PaperLib.Topology.SurfaceMappingClass.HyperbolicAxes

/-! # The full geometric period of an actual simple hyperbolic axis -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Metric Set Topology UpperHalfPlane TauCeti.UpperHalfPlane
open Matrix.SpecialLinearGroup
open scoped MatrixGroups Pointwise

namespace LowDimensionalTopology.Geometry.Teichmuller.PaperLibAxis

/-- The actual subgroup preserving the specified geometric line. -/
def lineStabilizer (Γ : Subgroup PSL(2, ℝ)) (h : PSL(2, ℝ)) : Subgroup PSL(2, ℝ) where
  carrier := {k | k ∈ Γ ∧ k • range (geodesicLine h) = range (geodesicLine h)}
  one_mem' := ⟨Γ.one_mem, by simp⟩
  mul_mem' := fun ha hb => ⟨Γ.mul_mem ha.1 hb.1, by rw [mul_smul, hb.2, ha.2]⟩
  inv_mem' := fun ha => ⟨Γ.inv_mem ha.1, (inv_smul_eq_iff).mpr ha.2.symm⟩

/-- A free orientation-preserving action has no reflection along a line. -/
theorem exists_translation_of_lineStabilizer
    (Γ : Subgroup PSL(2, ℝ)) [IsCancelSMul Γ ℍ] (h : PSL(2, ℝ))
    {k : PSL(2, ℝ)} (hk : k ∈ lineStabilizer Γ h) :
    ∃ t : ℝ, k = h * ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) * h⁻¹ := by
  have heq : range (geodesicLine h) = range (geodesicLine (k * h)) := by
    rw [← smul_range_geodesicLine]
    exact hk.2.symm
  rcases TopologicalSpace.eq_mul_dilation_or_pslS_of_range_geodesicLine_eq heq with
      ⟨r, hr⟩ | ⟨r, hr⟩
  · exact ⟨r, by rw [← hr]; group⟩
  · have hfix : k • geodesicLine h (-r / 2) = geodesicLine h (-r / 2) := by
      rw [smul_geodesicLine, hr, geodesicLine_mul_dilation, geodesicLine_mul_pslS]
      congr 1
      ring
    have hk1 : k = 1 := congrArg Subtype.val
      (IsCancelSMul.right_cancel (⟨k, hk.1⟩ : Γ) 1 (geodesicLine h (-r / 2))
        (by simpa using hfix))
    refine ⟨0, ?_⟩
    simp [hk1, Matrix.SpecialLinearGroup.dilation_zero]

theorem conj_dilation_injective (h : PSL(2, ℝ)) :
    Function.Injective (fun t : ℝ =>
      h * ((dilation t : SL(2, ℝ)) : PSL(2, ℝ)) * h⁻¹) := by
  intro s t hst
  have he := congrArg (fun k : PSL(2, ℝ) => k • geodesicLine h 0) hst
  simp only [mul_smul, smul_geodesicLine, inv_mul_cancel, mul_one,
    geodesicLine_mul_dilation, add_zero] at he
  exact (geodesicLine_injective h) he

/-- A nontrivial line translation in a free properly discontinuous group
determines a least positive period and the entire line stabilizer. -/
theorem exists_full_positive_period
    (Γ : Subgroup PSL(2, ℝ)) [IsCancelSMul Γ ℍ]
    [ProperlyDiscontinuousSMul Γ ℍ] {a : PSL(2, ℝ)} (ha : a ∈ Γ)
    (hh : IsHyperbolic a) :
    ∃ (δ : PSL(2, ℝ)) (T : ℝ), δ ∈ Γ ∧ δ ≠ 1 ∧ 0 < T ∧
      δ = hyperbolicAxis hh * ((dilation T : SL(2, ℝ)) : PSL(2, ℝ)) *
        (hyperbolicAxis hh)⁻¹ ∧
      lineStabilizer Γ (hyperbolicAxis hh) = Subgroup.zpowers δ := by
  let h := hyperbolicAxis hh
  let ℓ := translationLength hh
  have hℓ : 0 < ℓ := translationLength_pos hh
  let S := lineStabilizer Γ h
  have haS : a ∈ S := ⟨ha, smul_range_geodesicLine_hyperbolicAxis hh⟩
  let τ : S → ℝ := fun u => (exists_translation_of_lineStabilizer Γ h u.2).choose
  have hτ_eq : ∀ u : S, (u : PSL(2, ℝ)) =
      h * ((dilation (τ u) : SL(2, ℝ)) : PSL(2, ℝ)) * h⁻¹ := fun u =>
    (exists_translation_of_lineStabilizer Γ h u.2).choose_spec
  have hτ_inj : Function.Injective τ := fun u v huv =>
    Subtype.ext (by rw [hτ_eq u, hτ_eq v, huv])
  have hτ_mul : ∀ u v : S, τ (u * v) = τ u + τ v := fun u v =>
    conj_dilation_injective h (by
      dsimp only
      rw [← hτ_eq (u * v), Subgroup.coe_mul, hτ_eq u, hτ_eq v,
        Matrix.SpecialLinearGroup.dilation_add, QuotientGroup.mk_mul]
      group)
  have hτ_one : τ 1 = 0 := by have := hτ_mul 1 1; rw [mul_one] at this; linarith
  have hτ_inv : ∀ u : S, τ u⁻¹ = -τ u := fun u => by
    have := hτ_mul u u⁻¹
    rw [mul_inv_cancel, hτ_one] at this
    linarith
  have hτ_zpow : ∀ (u : S) (n : ℤ), τ (u ^ n) = (n : ℝ) * τ u := fun u n => by
    induction n using Int.induction_on with
    | zero => simp [hτ_one]
    | succ k ih => rw [zpow_add_one, hτ_mul, ih]; push_cast; ring
    | pred k ih => rw [zpow_sub_one, hτ_mul, hτ_inv, ih]; push_cast; ring
  have hτ_a : τ ⟨a, haS⟩ = ℓ := conj_dilation_injective h
    ((hτ_eq ⟨a, haS⟩).symm.trans (eq_conj_dilation_translationLength hh))
  let K : Set ℍ := closedBall (h • UpperHalfPlane.I) ℓ
  have hfin_G : Set.Finite {k : Γ | (k • K ∩ K).Nonempty} := by
    simpa [Set.image_smul] using
      ProperlyDiscontinuousSMul.finite_disjoint_inter_image (isCompact_closedBall _ _)
        (isCompact_closedBall _ _)
  let posSet : Set S := {u | 0 < τ u ∧ τ u ≤ ℓ}
  have hpos_fin : posSet.Finite := by
    let incl : S → Γ := fun u => ⟨u.1, u.2.1⟩
    have hinj : Function.Injective incl := fun u v huv =>
      Subtype.ext (congrArg (Subtype.val : Γ → PSL(2, ℝ)) huv)
    refine Set.Finite.of_finite_image (f := incl) (hfin_G.subset ?_) hinj.injOn
    rintro _ ⟨u, ⟨hu0, huℓ⟩, rfl⟩
    refine ⟨(u : PSL(2, ℝ)) • (h • UpperHalfPlane.I),
      ⟨h • UpperHalfPlane.I, Metric.mem_closedBall_self hℓ.le, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall, hτ_eq u]
    have hd : dist ((h * ((dilation (τ u) : SL(2, ℝ)) : PSL(2, ℝ)) * h⁻¹) •
        (h • UpperHalfPlane.I)) (h • UpperHalfPlane.I) = |τ u| := by
      rw [mul_smul, mul_smul, inv_smul_smul, ← one_smul PSL(2, ℝ) UpperHalfPlane.I,
        ← geodesicLine_zero 1, smul_geodesicLine, mul_one,
        ← one_mul ((dilation (τ u) : SL(2, ℝ)) : PSL(2, ℝ)), geodesicLine_mul_dilation,
        add_zero, smul_geodesicLine, mul_one, smul_geodesicLine, mul_one,
        dist_geodesicLine, sub_zero]
    rw [hd, abs_of_pos hu0]
    exact huℓ
  have hpos_ne : posSet.Nonempty := ⟨⟨a, haS⟩, by
    change 0 < τ ⟨a, haS⟩ ∧ τ ⟨a, haS⟩ ≤ ℓ
    rw [hτ_a]
    exact ⟨hℓ, le_rfl⟩⟩
  obtain ⟨δ, hδ_mem, hδ_min⟩ := hpos_fin.toFinset.exists_min_image τ (by simpa using hpos_ne)
  rw [Set.Finite.mem_toFinset] at hδ_mem
  have hδ0 : 0 < τ δ := hδ_mem.1
  have hmin : ∀ u : S, 0 < τ u → τ δ ≤ τ u := fun u hu0 => by
    rcases le_or_gt (τ u) ℓ with hle | hgt
    · exact hδ_min u (hpos_fin.mem_toFinset.mpr ⟨hu0, hle⟩)
    · exact hδ_mem.2.trans hgt.le
  have hgen : ∀ u : S, ∃ n : ℤ, u = δ ^ n := fun u => by
    let n : ℤ := ⌊τ u / τ δ⌋
    have hrem_nn : 0 ≤ τ (u * (δ ^ n)⁻¹) := by
      rw [hτ_mul, hτ_inv, hτ_zpow]
      nlinarith [Int.floor_le (τ u / τ δ), div_mul_cancel₀ (τ u) hδ0.ne']
    have hrem_lt : τ (u * (δ ^ n)⁻¹) < τ δ := by
      rw [hτ_mul, hτ_inv, hτ_zpow]
      nlinarith [Int.lt_floor_add_one (τ u / τ δ), div_mul_cancel₀ (τ u) hδ0.ne']
    have hrem0 : τ (u * (δ ^ n)⁻¹) = 0 :=
      (eq_or_lt_of_le hrem_nn).elim Eq.symm fun hp =>
        absurd (hmin _ hp) (not_le_of_gt hrem_lt)
    exact ⟨n, eq_of_mul_inv_eq_one (hτ_inj (hrem0.trans hτ_one.symm))⟩
  refine ⟨δ, τ δ, δ.2.1, ?_, hδ0, hτ_eq δ, ?_⟩
  · intro h1
    have : τ δ = 0 := by rw [show δ = 1 from Subtype.ext h1, hτ_one]
    linarith
  · ext x
    rw [Subgroup.mem_zpowers_iff]
    exact ⟨fun hx => let ⟨n, hn⟩ := hgen ⟨x, hx⟩
      ⟨n, by simpa using (congrArg Subtype.val hn).symm⟩,
      fun ⟨n, hn⟩ => hn ▸ S.zpow_mem δ.2 n⟩

end LowDimensionalTopology.Geometry.Teichmuller.PaperLibAxis
