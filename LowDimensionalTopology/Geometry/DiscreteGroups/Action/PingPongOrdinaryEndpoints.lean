module
public import LowDimensionalTopology.Geometry.DiscreteGroups.Action.PingPong

/-! Closed-cap ping-pong traps at an actual mirror fixed point. These bounds
control the closure of the full orbit, including points on cap frontiers. -/

@[expose] public section
set_option autoImplicit false
open Set
open scoped Pointwise

namespace LowDimensionalTopology.Geometry.DiscreteGroups

universe u v w

theorem pingPong_word_at_fixed_factor
    {ι : Type u} {H : ι → Type v} [∀ i, Group (H i)]
    {G : Type w} [Group G] {X : Type*} [MulAction G X]
    (f : ∀ i, H i →* G) (A : ι → Set X) (i₀ : ι) (z : X)
    (hpp : Pairwise fun i j => ∀ h : H i, h ≠ 1 → f i h • A j ⊆ A i)
    (hfix : ∀ h : H i₀, f i₀ h • z = z)
    (hstart : ∀ i, i ≠ i₀ → ∀ h : H i, h ≠ 1 → f i h • z ∈ A i)
    {i j : ι} (word : Monoid.CoprodI.NeWord H i j) :
    Monoid.CoprodI.lift f word.prod • z ∈ A i ∨
      (i = i₀ ∧ j = i₀ ∧ Monoid.CoprodI.lift f word.prod • z = z) := by
  induction word with
  | @singleton i h hh =>
    by_cases hi : i = i₀
    · subst i
      exact Or.inr ⟨rfl, rfl, by simpa using hfix h⟩
    · exact Or.inl (by simpa using hstart i hi h hh)
  | @append i j k l a hjk b ha hb =>
    rcases hb with hb | ⟨hk, _hl, hb⟩
    · left
      rw [Monoid.CoprodI.NeWord.append_prod, map_mul, mul_smul]
      exact (Monoid.CoprodI.lift_word_ping_pong f A hpp a hjk) (smul_mem_smul_set hb)
    · rcases ha with ha | ⟨_hi, hj, _ha⟩
      · left
        rw [Monoid.CoprodI.NeWord.append_prod, map_mul, mul_smul, hb]
        exact ha
      · exact False.elim (hjk (hj.trans hk.symm))

theorem pingPong_range_orbit_at_fixed_factor
    {ι : Type u} {H : ι → Type v} [∀ i, Group (H i)]
    {G : Type w} [Group G] {X : Type*} [MulAction G X]
    (f : ∀ i, H i →* G) (A : ι → Set X) (i₀ : ι) (z : X)
    (hpp : Pairwise fun i j => ∀ h : H i, h ≠ 1 → f i h • A j ⊆ A i)
    (hfix : ∀ h : H i₀, f i₀ h • z = z)
    (hstart : ∀ i, i ≠ i₀ → ∀ h : H i, h ≠ 1 → f i h • z ∈ A i)
    (g : G) (hg : g ∈ (Monoid.CoprodI.lift f).range) :
    g • z ∈ insert z (⋃ i, A i) := by
  classical
  obtain ⟨a, rfl⟩ := hg
  let word := Monoid.CoprodI.Word.equiv (M := H) a
  have hp : word.prod = a := (Monoid.CoprodI.Word.equiv (M := H)).symm_apply_apply a
  by_cases hw : word = Monoid.CoprodI.Word.empty
  · rw [← hp, hw, Monoid.CoprodI.Word.prod_empty, map_one, one_smul]
    exact mem_insert z _
  · obtain ⟨i, j, v, hv⟩ := Monoid.CoprodI.NeWord.of_word word hw
    have hvp : v.prod = a := by
      change v.toWord.prod = a
      rw [hv, hp]
    rw [← hvp]
    rcases pingPong_word_at_fixed_factor f A i₀ z hpp hfix hstart v with h | ⟨_, _, h⟩
    · exact mem_insert_of_mem _ (mem_iUnion.mpr ⟨i, h⟩)
    · rw [h]
      exact mem_insert z _

theorem pingPong_fixed_mirror_notMem_closure_orbit
    {ι : Type u} [Finite ι] {H : ι → Type v} [∀ i, Group (H i)]
    {G : Type w} [Group G] {X : Type*} [TopologicalSpace X] [T1Space X]
    [MulAction G X] [ContinuousConstSMul G X]
    (f : ∀ i, H i →* G) (σ : ι → G) (C : ι → Set X) (i₀ : ι) (z p : X)
    (hC : ∀ i, IsClosed (C i))
    (hCC : Pairwise fun i j => Disjoint (C i) (C j))
    (hcross : Pairwise fun i j => σ i • C j ⊆ C i)
    (hgen : ∀ i (h : H i), h ≠ 1 → f i h = σ i)
    (hz : z ∈ C i₀) (hzfix : σ i₀ • z = z)
    (hp : p ∈ C i₀) (hpfix : σ i₀ • p = p) (hpz : p ≠ z) :
    p ∉ closure (MulAction.orbit (Monoid.CoprodI.lift f).range z) := by
  classical
  let B : ι → Set X := fun i =>
    if i = i₀ then ⋃ j, ⋃ (_ : j ≠ i₀), σ i₀ • C j else C i
  have hBsub (i : ι) : B i ⊆ C i := by
    by_cases hi : i = i₀
    · subst i
      simp only [B, ite_eq_left rfl]
      exact iUnion_subset fun j => iUnion_subset fun hj => hcross hj.symm
    · simp only [B, ite_eq_right hi]
      exact Subset.rfl
  have hBclosed (i : ι) : IsClosed (B i) := by
    by_cases hi : i = i₀
    · simp only [B, ite_eq_left hi]
      exact isClosed_iUnion_of_finite fun j =>
        isClosed_iUnion_of_finite fun _ => (hC j).smul _
    · simpa only [B, ite_eq_right hi] using hC i
  have hpp : Pairwise fun i j => ∀ h : H i, h ≠ 1 → f i h • B j ⊆ B i := by
    intro i j hij h hh
    rw [hgen i h hh]
    by_cases hi : i = i₀
    · subst i
      have hj : j ≠ i₀ := hij.symm
      simp only [B, ite_eq_right hj, ite_eq_left rfl]
      exact subset_iUnion_of_subset j (subset_iUnion_of_subset hj Subset.rfl)
    · simp only [B, ite_eq_right hi]
      exact (smul_set_mono (hBsub j)).trans (hcross hij)
  have hfix (h : H i₀) : f i₀ h • z = z := by
    by_cases hh : h = 1
    · simp only [hh, map_one, one_smul]
    · rw [hgen i₀ h hh]
      exact hzfix
  have hstart (i : ι) (hi : i ≠ i₀) (h : H i) (hh : h ≠ 1) : f i h • z ∈ B i := by
    rw [hgen i h hh]
    simp only [B, ite_eq_right hi]
    exact hcross hi (smul_mem_smul_set hz)
  have horbit : MulAction.orbit (Monoid.CoprodI.lift f).range z ⊆ insert z (⋃ i, B i) := by
    rintro _ ⟨g, rfl⟩
    exact pingPong_range_orbit_at_fixed_factor f B i₀ z hpp hfix hstart g.val g.property
  have hclosed : IsClosed (insert z (⋃ i, B i)) := by
    rw [Set.insert_eq]
    exact isClosed_singleton.union (isClosed_iUnion_of_finite hBclosed)
  have hpnot : p ∉ insert z (⋃ i, B i) := by
    rintro (he | hmem)
    · exact hpz he
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
      by_cases hii : i = i₀
      · subst i
        simp only [B, ite_eq_left rfl] at hi
        obtain ⟨j, hj⟩ := mem_iUnion.mp hi
        obtain ⟨hji, q, hq, hqp⟩ := mem_iUnion.mp hj
        have hqeq : q = p := (MulAction.injective (σ i₀)) (hqp.trans hpfix.symm)
        exact Set.disjoint_left.mp (hCC hji.symm) hp (hqeq ▸ hq)
      · exact Set.disjoint_left.mp (hCC (Ne.symm hii)) hp (hBsub i hi)
  exact fun h => hpnot (closure_minimal horbit hclosed h)

end LowDimensionalTopology.Geometry.DiscreteGroups
