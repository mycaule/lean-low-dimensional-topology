module

public import Mathlib.Data.Finset.Max
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

/-! Metric distance controlled by finitely many crossing parameters. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces

/-- If every segment between consecutive members of a finite real cut has
endpoint distance at most `D`, the whole distance is bounded by the number
of resulting intervals times `D`. No regularity of the parameter is needed. -/
theorem dist_le_of_finite_real_cut
    {Y : Type*} [PseudoMetricSpace Y] (f : ℝ → Y) (E : Finset ℝ)
    (a b D : ℝ) (hab : a ≤ b)
    (hE : ∀ t ∈ E, t ∈ Ioo a b)
    (hgap : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b →
      (∀ t ∈ E, t ∉ Ioo x y) → dist (f x) (f y) ≤ D) :
    dist (f a) (f b) ≤ D * (E.card + 1) := by
  classical
  induction E using Finset.strongInductionOn generalizing a b with
  | _ E ih =>
    by_cases hne : E.Nonempty
    · let c := E.min' hne
      have hc : c ∈ E := E.min'_mem hne
      have hac : a < c := (hE c hc).1
      have hcb : c < b := (hE c hc).2
      have hleft : dist (f a) (f c) ≤ D := by
        apply hgap a c le_rfl hac.le hcb.le
        intro t ht htc
        exact (not_lt_of_ge (E.min'_le t ht)) htc.2
      have hright : dist (f c) (f b) ≤ D * ((E.erase c).card + 1) := by
        apply ih (E.erase c) (Finset.erase_ssubset hc) c b hcb.le
        · intro t ht
          obtain ⟨htc, htE⟩ := Finset.mem_erase.mp ht
          exact ⟨lt_of_le_of_ne (E.min'_le t htE) htc.symm, (hE t htE).2⟩
        · intro x y hcx hxy hyb hnone
          apply hgap x y (hac.le.trans hcx) hxy hyb
          intro t ht htx
          by_cases htc : t = c
          · subst t
            exact (not_lt_of_ge hcx) htx.1
          · exact hnone t (Finset.mem_erase.mpr ⟨htc, ht⟩) htx
      have hcard : (E.erase c).card + 1 = E.card := Finset.card_erase_add_one hc
      have hcardR : ((E.erase c).card : ℝ) + 1 = E.card := by exact_mod_cast hcard
      have hd := dist_triangle (f a) (f c) (f b)
      rw [hcardR] at hright
      nlinarith
    · have he : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst E
      simpa using hgap a b le_rfl hab le_rfl (by simp)

/-- A continuous arc avoiding the cut on an open parameter interval stays
in one complementary component. A bound on that component also bounds
both limiting endpoints, including endpoints lying on the cut. -/
theorem dist_endpoints_le_of_uniform_complement_bound
    {Y : Type*} [PseudoMetricSpace Y] (B : Set Y) (D : ℝ)
    (hD : 0 ≤ D)
    (hbound : ∀ z ∈ Bᶜ, ∀ u ∈ connectedComponentIn Bᶜ z,
      ∀ v ∈ connectedComponentIn Bᶜ z, dist u v ≤ D)
    (f : ℝ → Y) (hf : Continuous f) (a b : ℝ) (hab : a ≤ b)
    (havoid : ∀ t ∈ Ioo a b, f t ∉ B) : dist (f a) (f b) ≤ D := by
  rcases hab.eq_or_lt with rfl | hab
  · simpa only [dist_self] using hD
  let m := (a + b) / 2
  have hm : m ∈ Ioo a b := by dsimp only [m]; constructor <;> linarith
  let J := f '' Ioo a b
  have hJ : IsPreconnected J := isPreconnected_Ioo.image f hf.continuousOn
  have hsub : J ⊆ connectedComponentIn Bᶜ (f m) := by
    apply hJ.subset_connectedComponentIn ⟨m, hm, rfl⟩
    rintro _ ⟨t, ht, rfl⟩
    exact havoid t ht
  have ha : f a ∈ closure J := by
    apply mem_closure_image hf.continuousAt
    rw [closure_Ioo hab.ne]
    exact ⟨le_rfl, hab.le⟩
  have hb : f b ∈ closure J := by
    apply mem_closure_image hf.continuousAt
    rw [closure_Ioo hab.ne]
    exact ⟨hab.le, le_rfl⟩
  have hd : ∀ u ∈ J, ∀ v ∈ J, dist u v ∈ Iic D := by
    intro u hu v hv
    exact hbound (f m) (havoid m hm) u (hsub hu) v (hsub hv)
  exact isClosed_Iic.closure_subset (map_mem_closure₂ continuous_dist ha hb hd)

end LowDimensionalTopology.Geometry.Surfaces
