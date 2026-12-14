module

public import LowDimensionalTopology.Geometry.GeodesicRigidity.Chapter11.AdditiveInjection
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

public section

open Set
open scoped Topology

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

@[expose] def localMultiplicativeDefects {G : Type*} [Group G] {I : Set ℝ} (η : I → G) : Set G :=
  {d | ∃ (x y : I) (hxy : (x : ℝ) + (y : ℝ) ∈ I),
    d = η ⟨(x : ℝ) + (y : ℝ), hxy⟩ / (η x * η y)}

private theorem countable_preimage_of_countable_fibers {X Y : Type*} (f : X → Y)
    (hf : ∀ y, (f ⁻¹' {y}).Countable) {s : Set Y} (hs : s.Countable) :
    (f ⁻¹' s).Countable := by
  let : Countable s := hs.to_subtype
  apply (Set.countable_iUnion (fun y : s ↦ hf (y : Y))).mono
  intro x hx
  exact mem_iUnion.mpr ⟨⟨f x, hx⟩, rfl⟩

private theorem exponentiate_additive_defects {I : Set ℝ} (hI : I ∈ 𝓝 (0 : ℝ)) (k : I → ℝ)
    (hfib : ∀ y, (k ⁻¹' {y}).Countable) (hdef : (localAdditiveDefects k).Countable)
    (χ : AddChar ℝ ℂˣ) (hχ : ∀ z, (χ ⁻¹' {z}).Countable) :
    ∃ r > 0, Ioo (-r) r ⊆ I ∧ ∃ H : AddChar ℝ ℂˣ,
      (∀ l u : ℝ, l < u → ¬ (H '' Ioo l u).Countable) ∧
      ∃ D : Set ℂˣ, D.Countable ∧ ∀ t : I, (t : ℝ) ∈ Ioo (-r) r →
        ∃ d ∈ D, χ (k t) = H t * d := by
  obtain ⟨r, hr, hsub, B, hB, W, hW, hk⟩ :=
    countable_defect_additive_injection hI k hfib hdef
  let H := χ.compAddMonoidHom B
  have hH (z : ℂˣ) : (H ⁻¹' {z}).Countable := by
    change (B ⁻¹' (χ ⁻¹' {z})).Countable
    exact (hχ z).preimage hB
  refine ⟨r, hr, hsub, H, ?_, χ '' W, hW.image _, ?_⟩
  · intro l u hlu hc
    have hp := countable_preimage_of_countable_fibers H hH hc
    exact hlu.not_ge (Cardinal.Real.Ioo_countable_iff.mp
      (hp.mono (subset_preimage_image H (Ioo l u))))
  · intro t ht
    refine ⟨χ (k t - B t), ⟨k t - B t, hk t ht, rfl⟩, ?_⟩
    change χ (k t) = χ (B t) * χ (k t - B t)
    rw [← χ.map_add_eq_mul, add_comm (B t), sub_add_cancel]

private noncomputable def circleExponential : AddChar ℝ ℂˣ where
  toFun t := Circle.toUnits (Circle.exp t)
  map_zero_eq_one' := by rw [Circle.exp_zero, map_one]
  map_add_eq_mul' x y := by rw [Circle.exp_add, map_mul]

private theorem countable_circle_exp_fiber (z : Circle) : (Circle.exp ⁻¹' {z}).Countable := by
  apply (Set.countable_range (fun n : ℤ ↦ Complex.arg (z : ℂ) + (n : ℝ) * (2 * Real.pi))).mono
  intro t ht
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp ((show Circle.exp t = z from ht).trans
    (Circle.exp_arg z).symm)
  exact ⟨n, hn.symm⟩

private theorem countable_circleExponential_fiber (z : ℂˣ) :
    (circleExponential ⁻¹' {z}).Countable := by
  rcases eq_empty_or_nonempty (circleExponential ⁻¹' {z}) with he | ⟨t, ht⟩
  · rw [he]
    exact Set.countable_empty
  · apply (countable_circle_exp_fiber (Circle.exp t)).mono
    intro x hx
    change Circle.exp x = Circle.exp t
    apply Subtype.ext
    exact congrArg (Units.val : ℂˣ → ℂ) ((show circleExponential x = z from hx).trans
      (show circleExponential t = z from ht).symm)

theorem circle_character_of_countable_multiplicative_defects {I : Set ℝ}
    (hI : I ∈ 𝓝 (0 : ℝ)) (η : I → Circle) (hfib : ∀ z, (η ⁻¹' {z}).Countable)
    (hdef : (localMultiplicativeDefects η).Countable) :
    ∃ r > 0, Ioo (-r) r ⊆ I ∧ ∃ H : AddChar ℝ ℂˣ,
      (∀ l u : ℝ, l < u → ¬ (H '' Ioo l u).Countable) ∧
      ∃ D : Set ℂˣ, D.Countable ∧ ∀ t : I, (t : ℝ) ∈ Ioo (-r) r →
        ∃ d ∈ D, Circle.toUnits (η t) = H t * d := by
  let k (t : I) := Complex.arg (η t : ℂ)
  have hsection (t : I) : Circle.exp (k t) = η t := Circle.exp_arg (η t)
  have hkfib (y : ℝ) : (k ⁻¹' {y}).Countable := by
    apply (hfib (Circle.exp y)).mono
    intro t ht
    exact (hsection t).symm.trans (congrArg Circle.exp (show k t = y from ht))
  have hkdef : (localAdditiveDefects k).Countable := by
    apply (countable_preimage_of_countable_fibers Circle.exp countable_circle_exp_fiber hdef).mono
    rintro _ ⟨x, y, hxy, rfl⟩
    refine ⟨x, y, hxy, ?_⟩
    simp only [Circle.exp_sub, hsection, div_div]
  obtain ⟨r, hr, hsub, H, hH, D, hD, hloc⟩ :=
    exponentiate_additive_defects hI k hkfib hkdef circleExponential
      countable_circleExponential_fiber
  refine ⟨r, hr, hsub, H, hH, D, hD, fun t ht ↦ ?_⟩
  obtain ⟨d, hd, he⟩ := hloc t ht
  exact ⟨d, hd, (congrArg Circle.toUnits (hsection t)).symm.trans he⟩

private noncomputable def positiveExponential : AddChar ℝ ℂˣ where
  toFun t := Units.mk0 ((Real.exp t : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero t))
  map_zero_eq_one' := by
    apply Units.ext
    simp
  map_add_eq_mul' x y := by
    apply Units.ext
    simp [Real.exp_add]

private theorem positiveExponential_injective : Function.Injective positiveExponential :=
  fun _ _ he ↦ Real.exp_injective (Complex.ofReal_injective (congrArg (Units.val : ℂˣ → ℂ) he))

private theorem sign_of_real_log (z : ℝˣ) :
    (z : ℝ) = Real.exp (Real.log (z : ℝ)) ∨ (z : ℝ) = -Real.exp (Real.log (z : ℝ)) := by
  rw [Real.exp_log_eq_abs z.ne_zero]
  rcases le_total 0 (z : ℝ) with hp | hn
  · exact Or.inl (abs_of_nonneg hp).symm
  · exact Or.inr (by rw [abs_of_nonpos hn, neg_neg])

theorem split_character_of_countable_multiplicative_defects {I : Set ℝ}
    (hI : I ∈ 𝓝 (0 : ℝ)) (η : I → ℝˣ) (hfib : ∀ z, (η ⁻¹' {z}).Countable)
    (hdef : (localMultiplicativeDefects η).Countable) :
    ∃ r > 0, Ioo (-r) r ⊆ I ∧ ∃ H : AddChar ℝ ℂˣ,
      (∀ l u : ℝ, l < u → ¬ (H '' Ioo l u).Countable) ∧
      ∃ D : Set ℂˣ, D.Countable ∧ ∀ t : I, (t : ℝ) ∈ Ioo (-r) r →
        ∃ d ∈ D, Units.map Complex.ofRealHom.toMonoidHom (η t) = H t * d := by
  let k (t : I) := Real.log (η t : ℝ)
  have hkfib (y : ℝ) : (k ⁻¹' {y}).Countable := by
    let z := Units.mk0 (Real.exp y) (Real.exp_ne_zero y)
    apply ((hfib z).union (hfib (-z))).mono
    intro t ht
    have hs := sign_of_real_log (η t)
    change (η t : ℝ) = Real.exp (k t) ∨ (η t : ℝ) = -Real.exp (k t) at hs
    rw [show k t = y from ht] at hs
    exact hs.elim (fun h ↦ Or.inl (Units.ext h)) (fun h ↦ Or.inr (Units.ext h))
  have hkdef : (localAdditiveDefects k).Countable := by
    apply (hdef.image (fun z : ℝˣ ↦ Real.log (z : ℝ))).mono
    rintro _ ⟨x, y, hxy, rfl⟩
    let t : I := ⟨(x : ℝ) + (y : ℝ), hxy⟩
    refine ⟨η t / (η x * η y), ⟨x, y, hxy, rfl⟩, ?_⟩
    simp only [Units.val_div_eq_div_val, Units.val_mul, Real.log_div (η t).ne_zero
      (mul_ne_zero (η x).ne_zero (η y).ne_zero), Real.log_mul (η x).ne_zero (η y).ne_zero]
    change k t - (k x + k y) = k t - k x - k y
    exact (sub_sub (k t) (k x) (k y)).symm
  obtain ⟨r, hr, hsub, H, hH, D, hD, hloc⟩ :=
    exponentiate_additive_defects hI k hkfib hkdef positiveExponential
      (fun z ↦ (Set.countable_singleton z).preimage positiveExponential_injective)
  refine ⟨r, hr, hsub, H, hH, D ∪ Neg.neg '' D, hD.union (hD.image Neg.neg), fun t ht ↦ ?_⟩
  obtain ⟨d, hd, he⟩ := hloc t ht
  rcases sign_of_real_log (η t) with hp | hn
  · refine ⟨d, Or.inl hd, Eq.trans ?_ he⟩
    apply Units.ext
    change ((η t : ℝ) : ℂ) = ((Real.exp (k t) : ℝ) : ℂ)
    exact congrArg ((↑) : ℝ → ℂ) hp
  · refine ⟨-d, Or.inr ⟨d, hd, rfl⟩, ?_⟩
    calc
      Units.map Complex.ofRealHom.toMonoidHom (η t) = -positiveExponential (k t) := by
        apply Units.ext
        change ((η t : ℝ) : ℂ) = -((Real.exp (k t) : ℝ) : ℂ)
        simpa only [Complex.ofReal_neg] using congrArg ((↑) : ℝ → ℂ) hn
      _ = H t * -d := by rw [he, mul_neg]

end LowDimensionalTopology.Geometry.GeodesicRigidity
