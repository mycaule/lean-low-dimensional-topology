module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter11.GenericDefect
public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter13.CharacterDefects

/-! # Consecutive powers modulo the countable group of defects -/

@[expose] public section
noncomputable section

open Function Set Filter

namespace LowDimensionalTopology.Geometry.GeodesicRigidity.December2026

variable {G : Type*} [CommGroup G] {I : Set ℝ} (η : I → G)

theorem countable_defect_group (hd : (localMultiplicativeDefects η).Countable) :
    ((Subgroup.closure (localMultiplicativeDefects η) : Subgroup G) : Set G).Countable := by
  let : Countable (localMultiplicativeDefects η) := hd.to_subtype
  let : Countable (FreeGroup (localMultiplicativeDefects η)) := inferInstanceAs (Countable (Quot _))
  rw [FreeGroup.closure_eq_range, MonoidHom.coe_range]
  exact countable_range _

private theorem quotient_nat_multiple (D : Subgroup G) (hD : localMultiplicativeDefects η ⊆ D)
    (t : ℝ) (n : ℕ) (hn : 1 ≤ n) (h : ∀ k : ℕ, k ≤ n → (k : ℝ) * t ∈ I) (ht : t ∈ I) :
    (η ⟨n * t, h n le_rfl⟩ : G ⧸ D) = (η ⟨t, ht⟩ : G ⧸ D) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hm := ih (fun i hi => h i (Nat.le_succ_of_le hi))
    rw [pow_succ, ← hm, ← QuotientGroup.mk_mul, QuotientGroup.eq_iff_div_mem]
    apply hD
    have he : ((n + 1 : ℕ) : ℝ) * t = n * t + t := by push_cast; ring
    exact ⟨⟨n * t, h n (Nat.le_succ _)⟩, ⟨t, ht⟩, he ▸ h _ le_rfl, by simp only [he]⟩

theorem consecutive_powers {r : ℝ} (hI : Ioo (-r) r ⊆ I)
    {n : ℕ} (hn : 0 < n) (x y : I) (hy : (y : ℝ) ∈ Ioo (-r) r)
    (he : (y : ℝ) = (1 + 1 / (n : ℝ)) * x) :
    η y ^ n / η x ^ (n + 1) ∈ Subgroup.closure (localMultiplicativeDefects η) := by
  let D := Subgroup.closure (localMultiplicativeDefects η)
  have hD : localMultiplicativeDefects η ⊆ D := Subgroup.subset_closure
  let t := (x : ℝ) / n
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hx : (n : ℝ) * t = (x : ℝ) := mul_div_cancel₀ _ hn'
  have hyt : ((n + 1 : ℕ) : ℝ) * t = (y : ℝ) := by
    rw [he]
    dsimp [t]
    push_cast
    field_simp
  have h (k : ℕ) (hk : k ≤ n + 1) : (k : ℝ) * t ∈ I := by
    apply hI
    apply abs_lt.mp
    refine lt_of_le_of_lt ?_ (abs_lt.mpr hy)
    rw [← hyt, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (abs_nonneg _)
  have ht : t ∈ I := by simpa using h 1 (by omega)
  have a := quotient_nat_multiple η D hD t n hn (fun k hk => h k (by omega)) ht
  have b := quotient_nat_multiple η D hD t (n+1) (by omega) h ht
  have h₁ : (η x : G ⧸ D) = (η ⟨t, ht⟩ : G ⧸ D) ^ n := by simpa only [hx] using a
  have h₂ : (η y : G ⧸ D) = (η ⟨t, ht⟩ : G ⧸ D) ^ (n+1) := by simpa only [hyt] using b
  change _ ∈ D
  rw [← QuotientGroup.eq_iff_div_mem, QuotientGroup.mk_pow, QuotientGroup.mk_pow, h₁, h₂,
    ← pow_mul, ← pow_mul, Nat.mul_comm]

end LowDimensionalTopology.Geometry.GeodesicRigidity.December2026
