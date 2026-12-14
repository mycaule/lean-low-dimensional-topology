module

public import Mathlib.Algebra.Module.LinearMap.Rat
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Countable
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.Choose

public section

open Set
open scoped Topology Cardinal

namespace LowDimensionalTopology.Geometry.GeodesicRigidity

@[expose] def localAdditiveDefects {I : Set ℝ} (h : I → ℝ) : Set ℝ :=
  {d | ∃ (x y : I) (hxy : (x : ℝ) + (y : ℝ) ∈ I),
    d = h ⟨(x : ℝ) + (y : ℝ), hxy⟩ - h x - h y}

private theorem exists_large_scale {r : ℝ} (hr : 0 < r) (a : ℝ) :
    ∃ n : ℕ, 0 < n ∧ a < (n : ℝ) * r := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (a / r) 0)
  exact ⟨n, Nat.cast_pos.mp ((le_max_right _ _).trans_lt hn),
    (div_lt_iff₀ hr).mp ((le_max_left _ _).trans_lt hn)⟩

private theorem abs_div_scale_lt {x r : ℝ} {n : ℕ} (hn : 0 < n) (hx : |x| < (n : ℝ) * r) :
    |x / (n : ℝ)| < r := by
  rw [abs_div, Nat.abs_cast, div_lt_iff₀ (Nat.cast_pos.mpr hn)]
  exact hx.trans_eq (mul_comm _ _)

private theorem scale_div_cancel (x : ℝ) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * (x / (n : ℝ)) = x := by
  rw [mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

private theorem local_sum_subdivide {V : Type*} [AddCommGroup V] {r : ℝ} (k : ℝ → V)
    (h0 : k 0 = 0)
    (hk : ∀ x y : ℝ, |x| < r → |y| < r → |x + y| < r → k (x + y) = k x + k y)
    (t : ℝ) (ht : |t| < r) (n : ℕ) (hn : 0 < n) : k t = n • k (t / (n : ℝ)) := by
  let z := t / (n : ℝ)
  have hlast : (n : ℝ) * z = t := scale_div_cancel t hn
  have hsmall (j : ℕ) (hj : j ≤ n) : |(j : ℝ) * z| < r := by
    calc
      |(j : ℝ) * z| = (j : ℝ) * |z| := by rw [abs_mul, Nat.abs_cast]
      _ ≤ (n : ℝ) * |z| := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (abs_nonneg _)
      _ = |(n : ℝ) * z| := by rw [abs_mul, Nat.abs_cast]
      _ = |t| := congrArg abs hlast
      _ < r := ht
  have hz : |z| < r := by simpa using hsmall 1 hn
  have iter (j : ℕ) (hj : j ≤ n) : k ((j : ℝ) * z) = j • k z := by
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      have hj' := Nat.le_of_succ_le hj
      have hnext : |(j : ℝ) * z + z| < r := by
        simpa only [Nat.cast_succ, add_mul, one_mul] using hsmall (j + 1) hj
      rw [Nat.cast_succ, add_mul, one_mul, hk _ _ (hsmall j hj') hz hnext, ih hj', succ_nsmul]
  simpa only [hlast] using iter n le_rfl

private theorem extend_local_add {V : Type*} [AddCommGroup V] {r : ℝ} (hr : 0 < r)
    (k : ℝ → V)
    (hk : ∀ x y : ℝ, |x| < r → |y| < r → |x + y| < r → k (x + y) = k x + k y) :
    ∃ f : ℝ →+ V, ∀ x : ℝ, |x| < r → f x = k x := by
  have hzero : |(0 : ℝ)| < r := by simpa using hr
  have hk0 : k 0 = 0 := by
    have h := hk 0 0 hzero hzero (by simpa using hzero)
    exact add_left_cancel (show k 0 + k 0 = k 0 + 0 by simpa using h.symm)
  have scales (x : ℝ) : ∃ n : ℕ, 0 < n ∧ |x / (n : ℝ)| < r := by
    obtain ⟨n, hn, hx⟩ := exists_large_scale hr |x|
    exact ⟨n, hn, abs_div_scale_lt hn hx⟩
  choose N hN hsmall using scales
  let g (x : ℝ) := N x • k (x / (N x : ℝ))
  have value (x : ℝ) (m : ℕ) (hm : 0 < m) (hx : |x / (m : ℝ)| < r) :
      g x = m • k (x / (m : ℝ)) := by
    let n := N x
    have he : x / (n : ℝ) / (m : ℝ) = x / (m : ℝ) / (n : ℝ) := by
      rw [div_div, div_div, mul_comm (n : ℝ) (m : ℝ)]
    change n • k (x / (n : ℝ)) = m • k (x / (m : ℝ))
    calc
      n • k (x / (n : ℝ)) = n • (m • k (x / (n : ℝ) / (m : ℝ))) :=
        congrArg (fun v : V => n • v) (local_sum_subdivide k hk0 hk _ (hsmall x) m hm)
      _ = m • (n • k (x / (m : ℝ) / (n : ℝ))) := by rw [he, smul_comm n m]
      _ = m • k (x / (m : ℝ)) :=
        congrArg (fun v : V => m • v) (local_sum_subdivide k hk0 hk _ hx n (hN x)).symm
  have hadd (x y : ℝ) : g (x + y) = g x + g y := by
    let a := max |x| (max |y| |x + y|)
    obtain ⟨n, hn, ha⟩ := exists_large_scale hr a
    have hx : |x / (n : ℝ)| < r := abs_div_scale_lt hn ((le_max_left _ _).trans_lt ha)
    have hy : |y / (n : ℝ)| < r := abs_div_scale_lt hn
      (((le_max_left |y| _).trans (le_max_right |x| _)).trans_lt ha)
    have hxy : |(x + y) / (n : ℝ)| < r := abs_div_scale_lt hn
      (((le_max_right |y| _).trans (le_max_right |x| _)).trans_lt ha)
    have hsum : |x / (n : ℝ) + y / (n : ℝ)| < r := by rwa [← add_div]
    rw [value (x + y) n hn hxy, value x n hn hx, value y n hn hy,
      add_div, hk _ _ hx hy hsum, smul_add]
  refine ⟨AddMonoidHom.mk' g hadd, fun x hx => ?_⟩
  simpa using value x 1 Nat.zero_lt_one (by simpa using hx)

private theorem countable_error_space {D : Set ℝ} (hD : D.Countable) :
    ∃ W : Submodule ℚ ℝ, D ⊆ W ∧ (W : Set ℝ).Countable ∧ ℵ₀ ≤ Module.rank ℚ W := by
  have hrank : ℵ₀ ≤ Module.rank ℚ ℝ := by
    rw [Real.rank_rat_real]
    exact Cardinal.aleph0_le_continuum
  obtain ⟨s, hs, hlin⟩ := le_rank_iff_exists_linearIndependent.mp hrank
  have hsc : s.Countable := Cardinal.le_aleph0_iff_set_countable.mp hs.le
  let T := D ∪ s
  let W := Submodule.span ℚ T
  let : Countable T := (hD.union hsc).to_subtype
  have hW : Countable W := by
    simpa only [Subtype.range_coe] using
      (inferInstance : Countable (Submodule.span ℚ (Set.range ((↑) : T → ℝ))))
  refine ⟨W, fun x hx => Submodule.subset_span (show x ∈ T from Or.inl hx), hW.to_set, ?_⟩
  calc
    ℵ₀ = Module.rank ℚ (Submodule.span ℚ s) := ((rank_span_set hlin).trans hs).symm
    _ ≤ Module.rank ℚ W := Submodule.rank_mono
      (Submodule.span_mono (show s ⊆ T from fun _ hx => Or.inr hx))

private theorem countable_ker_of_local_fibers {I : Set ℝ} {r : ℝ} (hr : 0 < r)
    (hI : Ioo (-r) r ⊆ I) (h : I → ℝ) (hfib : ∀ a : ℝ, (h ⁻¹' {a}).Countable)
    (W : Submodule ℚ ℝ) (hW : (W : Set ℝ).Countable) (β : ℝ →ₗ[ℚ] ℝ ⧸ W)
    (hβ : ∀ t : I, |(t : ℝ)| < r → β t = W.mkQ (h t)) : (β.ker : Set ℝ).Countable := by
  let : Countable W := hW.to_subtype
  have hpre : (h ⁻¹' (W : Set ℝ)).Countable := by
    apply (Set.countable_iUnion fun w : W => hfib (w : ℝ)).mono
    intro t ht
    exact mem_iUnion.mpr ⟨⟨h t, ht⟩, rfl⟩
  let S := Subtype.val '' (h ⁻¹' (W : Set ℝ))
  have hS : S.Countable := hpre.image Subtype.val
  have hlocal (x : ℝ) (hx : |x| < r) (hxK : x ∈ β.ker) : x ∈ S := by
    let t : I := ⟨x, hI (abs_lt.mp hx)⟩
    have hq : W.mkQ (h t) = 0 := (hβ t hx).symm.trans hxK
    exact ⟨t, (Submodule.Quotient.mk_eq_zero W).mp hq, rfl⟩
  apply (Set.countable_iUnion fun n : ℕ => hS.image (fun x : ℝ => (n : ℝ) * x)).mono
  intro x hx
  obtain ⟨n, hn, hxr⟩ := exists_large_scale hr |x|
  have hdiv : x / (n : ℝ) = ((n : ℚ)⁻¹) • x := by
    rw [Algebra.smul_def, map_inv₀, map_natCast, div_eq_mul_inv, mul_comm]
  have hxK : x / (n : ℝ) ∈ β.ker := by
    rw [hdiv]
    exact β.ker.smul_mem ((n : ℚ)⁻¹) hx
  exact mem_iUnion.mpr ⟨n, x / (n : ℝ), hlocal _ (abs_div_scale_lt hn hxr) hxK,
    scale_div_cancel x hn⟩

private theorem injective_lift_of_countable_ker (W : Submodule ℚ ℝ) (hrank : ℵ₀ ≤ Module.rank ℚ W)
    (β : ℝ →ₗ[ℚ] ℝ ⧸ W) (hK : (β.ker : Set ℝ).Countable) :
    ∃ B : ℝ →ₗ[ℚ] ℝ, Function.Injective B ∧ ∀ x : ℝ, W.mkQ (B x) = β x := by
  have hr : Module.rank ℚ β.ker ≤ Module.rank ℚ W :=
    ((rank_le_card ℚ β.ker).trans hK.le_aleph0).trans hrank
  obtain ⟨j, hj⟩ := rank_le_iff_exists_linearMap.mp hr
  obtain ⟨e, he⟩ := j.exists_extend
  obtain ⟨s, hs⟩ := W.mkQ.exists_rightInverse_of_surjective W.range_mkQ
  let B := s.comp β + W.subtype.comp e
  have hq (x : ℝ) : W.mkQ (B x) = β x := by
    change W.mkQ (s (β x) + (e x : ℝ)) = β x
    have hsx : W.mkQ (s (β x)) = β x := LinearMap.ext_iff.mp hs (β x)
    have hex : W.mkQ (e x : ℝ) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (e x).property
    rw [map_add, hsx, hex, add_zero]
  refine ⟨B, LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_), hq⟩
  intro x hx
  have hβx : β x = 0 := by rw [← hq x, hx, map_zero]
  let t : β.ker := ⟨x, hβx⟩
  have het : e x = j t := LinearMap.ext_iff.mp he t
  change s (β x) + (e x : ℝ) = 0 at hx
  rw [hβx, map_zero, zero_add] at hx
  have hjt : j t = j 0 := by
    rw [map_zero, ← het]
    exact Subtype.ext hx
  exact congrArg Subtype.val (hj hjt)

theorem countable_defect_additive_injection {I : Set ℝ} (hI : I ∈ 𝓝 (0 : ℝ)) (h : I → ℝ)
    (hfib : ∀ a : ℝ, (h ⁻¹' {a}).Countable) (hdef : (localAdditiveDefects h).Countable) :
    ∃ r > 0, Ioo (-r) r ⊆ I ∧ ∃ B : ℝ →+ ℝ, Function.Injective B ∧
      ∃ W₀ : Set ℝ, W₀.Countable ∧ ∀ t : I, (t : ℝ) ∈ Ioo (-r) r → h t - B t ∈ W₀ := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hI
  have inI : Ioo (-r) r ⊆ I := by
    intro x hx
    apply hball
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using abs_lt.mpr hx
  obtain ⟨W, hDW, hW, hrank⟩ := countable_error_space hdef
  let k (x : ℝ) : ℝ ⧸ W := if hx : x ∈ I then W.mkQ (h ⟨x, hx⟩) else 0
  have hk (x : ℝ) (hx : x ∈ I) : k x = W.mkQ (h ⟨x, hx⟩) := dite_eq_left hx
  have hadd (x y : ℝ) (hx : |x| < r) (hy : |y| < r) (hxy : |x + y| < r) :
      k (x + y) = k x + k y := by
    let t : I := ⟨x, inI (abs_lt.mp hx)⟩
    let u : I := ⟨y, inI (abs_lt.mp hy)⟩
    have hs : x + y ∈ I := inI (abs_lt.mp hxy)
    rw [hk _ hs, hk _ t.property, hk _ u.property, ← map_add]
    apply (Submodule.Quotient.eq W).mpr
    rw [← sub_sub]
    exact hDW ⟨t, u, hs, rfl⟩
  obtain ⟨f, hf⟩ := extend_local_add hr k hadd
  let β := f.toRatLinearMap
  have hβ (t : I) (ht : |(t : ℝ)| < r) : β t = W.mkQ (h t) :=
    (hf t ht).trans (hk t t.property)
  have hK := countable_ker_of_local_fibers hr inI h hfib W hW β hβ
  obtain ⟨B, hB, hq⟩ := injective_lift_of_countable_ker W hrank β hK
  refine ⟨r, hr, inI, B.toAddMonoidHom, hB, W, hW, ?_⟩
  intro t ht
  exact (Submodule.Quotient.eq W).mp ((hβ t (abs_lt.mpr ht)).symm.trans (hq t).symm)

end LowDimensionalTopology.Geometry.GeodesicRigidity
