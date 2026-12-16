/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.GeodesicRigidityWP.Pants.Graph
public import Mathlib.Basic.Real.Basic

/-!
# Recovering a scale from the two edge labels

Only the ordering and negativity of the two model scalars are used. Thus the
argument applies to any intrinsic invariant with the stated scaling law.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe u v u' v'

namespace LowDimensionalTopology.Geometry.GeodesicRigidityWP.Pants

namespace Graph

/-- The scalar of the elementary stratum obtained by unpinching an edge. -/
def label (G : Graph) (σtorus σsphere : ℝ) (e : G.Edge) : ℝ := by
  classical
  exact if G.IsLoop e then σtorus else σsphere

theorem label_of_loop (G : Graph) (σtorus σsphere : ℝ) {e : G.Edge}
    (h : G.IsLoop e) : G.label σtorus σsphere e = σtorus := by
  simp [label, h]

theorem label_of_nonloop (G : Graph) (σtorus σsphere : ℝ) {e : G.Edge}
    (h : ¬G.IsLoop e) : G.label σtorus σsphere e = σsphere := by
  simp [label, h]

theorem label_le_sphere (G : Graph) {σtorus σsphere : ℝ}
    (hmodels : σtorus < σsphere) (e : G.Edge) :
    G.label σtorus σsphere e ≤ σsphere := by
  classical
  by_cases h : G.IsLoop e
  · simpa [label, h] using hmodels.le
  · simp [label, h]

theorem label_lt_sphere_iff (G : Graph) {σtorus σsphere : ℝ}
    (hmodels : σtorus < σsphere) (e : G.Edge) :
    G.label σtorus σsphere e < σsphere ↔ G.IsLoop e := by
  classical
  by_cases h : G.IsLoop e <;> simp [label, h, hmodels]

/-- The maximum of the labels is the sphere label for every allowed pants graph. -/
theorem label_maximum (G : Graph) {g n : ℕ} (hc : G.simple.Connected)
    (ht : G.HasType g n) (hcomplexity : 5 ≤ 3 * g + n)
    {σtorus σsphere : ℝ} (hmodels : σtorus < σsphere) :
    (∀ e, G.label σtorus σsphere e ≤ σsphere) ∧
      ∃ e, G.label σtorus σsphere e = σsphere := by
  obtain ⟨e, he⟩ := G.exists_nonloop hc ht hcomplexity
  exact ⟨G.label_le_sphere hmodels, e, G.label_of_nonloop _ _ he⟩

/-- The maximum is stated intrinsically as a greatest element of the spectrum. -/
theorem label_isGreatest (G : Graph) {g n : ℕ} (hc : G.simple.Connected)
    (ht : G.HasType g n) (hcomplexity : 5 ≤ 3 * g + n)
    {σtorus σsphere : ℝ} (hmodels : σtorus < σsphere) :
    IsGreatest (Set.range (G.label σtorus σsphere)) σsphere := by
  obtain ⟨hbound, e, he⟩ := G.label_maximum hc ht hcomplexity hmodels
  refine ⟨⟨e, he⟩, ?_⟩
  rintro x ⟨i, rfl⟩
  exact hbound i

/-- The number of elementary labels strictly below the maximum sphere label. -/
def lowerLabelCount (G : Graph) (σtorus σsphere : ℝ) : ℕ := by
  classical
  exact Fintype.card {e : G.Edge // G.label σtorus σsphere e < σsphere}

theorem lowerLabelCount_eq_loopCount (G : Graph) {σtorus σsphere : ℝ}
    (hmodels : σtorus < σsphere) :
    G.lowerLabelCount σtorus σsphere = G.loopCount := by
  classical
  unfold lowerLabelCount loopCount
  exact Fintype.card_congr (Equiv.subtypeEquivRight (G.label_lt_sphere_iff hmodels))

/-- Equality of edge labels recognizes loops. -/
theorem isLoop_iff_of_label_eq {G : Graph.{u, v}} {H : Graph.{u', v'}}
    {σtorus σsphere : ℝ} (hmodels : σtorus < σsphere)
    {e : G.Edge} {f : H.Edge}
    (h : H.label σtorus σsphere f = G.label σtorus σsphere e) :
    H.IsLoop f ↔ G.IsLoop e := by
  rw [← H.label_lt_sphere_iff hmodels, ← G.label_lt_sphere_iff hmodels, h]

/-- A label-preserving edge equivalence preserves the loop count. -/
theorem loopCount_eq_of_labelEquiv {G : Graph.{u, v}} {H : Graph.{u', v'}}
    {σtorus σsphere : ℝ} (hmodels : σtorus < σsphere)
    (e : G.Edge ≃ H.Edge)
    (hlabel : ∀ i, H.label σtorus σsphere (e i) = G.label σtorus σsphere i) :
    G.loopCount = H.loopCount := by
  classical
  unfold loopCount
  apply Fintype.card_congr
  exact e.subtypeEquiv (fun i => (isLoop_iff_of_label_eq hmodels (hlabel i)).symm)

/-- A positive common rescaling of all elementary labels must have scale one. -/
theorem scale_eq_one {G : Graph.{u, v}} {H : Graph.{u', v'}}
    {g₁ n₁ g₂ n₂ : ℕ} (hG : G.simple.Connected) (hH : H.simple.Connected)
    (htG : G.HasType g₁ n₁) (htH : H.HasType g₂ n₂)
    (hcomplexityG : 5 ≤ 3 * g₁ + n₁) (hcomplexityH : 5 ≤ 3 * g₂ + n₂)
    {σtorus σsphere c : ℝ} (hmodels : σtorus < σsphere) (hnegative : σsphere < 0)
    (hc : 0 < c) (e : G.Edge ≃ H.Edge)
    (hscale : ∀ i, H.label σtorus σsphere (e i) = G.label σtorus σsphere i / c) :
    c = 1 := by
  obtain ⟨i, hi⟩ := G.exists_nonloop hG htG hcomplexityG
  obtain ⟨j, hj⟩ := H.exists_nonloop hH htH hcomplexityH
  have hm (k : G.Edge) :
      H.label σtorus σsphere (e k) * c = G.label σtorus σsphere k := by
    rw [hscale k, div_mul_cancel₀ _ hc.ne']
  have hleft : σsphere ≤ σsphere * c := by
    calc
      σsphere = H.label σtorus σsphere (e i) * c := by
        rw [hm i, G.label_of_nonloop _ _ hi]
      _ ≤ σsphere * c := mul_le_mul_of_nonneg_right (H.label_le_sphere hmodels _) hc.le
  have hright : σsphere * c ≤ σsphere := by
    calc
      σsphere * c = G.label σtorus σsphere (e.symm j) := by
        simpa only [Equiv.apply_symm_apply, H.label_of_nonloop _ _ hj] using hm (e.symm j)
      _ ≤ σsphere := G.label_le_sphere hmodels _
  have heq : σsphere * c = σsphere * 1 := by
    simpa only [mul_one] using le_antisymm hright hleft
  exact mul_left_cancel₀ hnegative.ne heq

end Graph

end LowDimensionalTopology.Geometry.GeodesicRigidityWP.Pants
