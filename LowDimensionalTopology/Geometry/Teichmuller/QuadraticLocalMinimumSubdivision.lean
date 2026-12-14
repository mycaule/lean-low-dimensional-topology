/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import LowDimensionalTopology.Geometry.Teichmuller.NativeQuadraticLocalFiniteness
public import LowDimensionalTopology.Geometry.Teichmuller.QuadraticFiniteMinimumFibers
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! Finite subdivision of the actual local quadratic geodesic into finite
all-path minima. This is a local consequence of the unchanged parameter
definition; it does not use the desired global uniqueness or minimality. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter Metric
open scoped Topology ENNReal Manifold ContDiff

namespace LowDimensionalTopology.Geometry.Teichmuller

open LiZhongQC

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The literal increasing affine subpath has at most the original
subinterval length, without any minimality or finiteness assumption. -/
theorem quadratic_subpath_length_le {q : S → ℂ → ℂ} {a b : S}
    (γ : Path a b) (s t : unitInterval) (hst : s < t) :
    phiLengthPath q (γ.subpath s t) ≤ phiLengthOn q γ (s : ℝ) (t : ℝ) := by
  let L : ℝ := (t : ℝ) - (s : ℝ)
  let A : ℝ → ℝ := fun u => L * u + (s : ℝ)
  have hL : 0 < L := sub_pos.mpr hst
  have hcomb (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      (Icc.convexComb s t ⟨u, hu⟩ : ℝ) = A u := by
    rw [Icc.coe_convexComb]
    dsimp only [A, L]
    ring
  have hA (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : A u ∈ Icc (0 : ℝ) 1 := by
    rw [← hcomb u hu]
    exact (Icc.convexComb s t ⟨u, hu⟩).property
  have hext (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      (γ.subpath s t).extend u = γ.extend (A u) := by
    rw [Path.extend_apply _ hu]
    change γ (Icc.convexComb s t ⟨u, hu⟩) = γ.extend (A u)
    rw [Path.extend_apply γ (hA u hu)]
    exact congrArg γ (Subtype.ext (hcomb u hu))
  have h := s25i_transport (q := q) γ (γ.subpath s t) (l := L) (m := (s : ℝ))
    (x := 0) (y := 1) hL zero_le_one hext
  change phiLengthPath q (γ.subpath s t) ≤
    phiLengthOn q γ (L * 0 + s) (L * 1 + s) at h
  simpa only [mul_zero, zero_add, mul_one, L, sub_add_cancel] using h

/-- Affine restriction preserves exactly the length on the original
increasing interval, without any finiteness or minimizing assumption. -/
theorem quadratic_subpath_length_eq {q : S → ℂ → ℂ} {a b : S}
    (γ : Path a b) (s t : unitInterval) (hst : s < t) :
    phiLengthPath q (γ.subpath s t) = phiLengthOn q γ (s : ℝ) (t : ℝ) := by
  apply le_antisymm (quadratic_subpath_length_le γ s t hst)
  let L : ℝ := (t : ℝ) - (s : ℝ)
  let A : ℝ → ℝ := fun u => 1 / L * u + -(s : ℝ) / L
  have hL : 0 < L := sub_pos.mpr hst
  have hLne : (t : ℝ) - s ≠ 0 := hL.ne'
  have hA (u : ℝ) (hu : u ∈ Icc (s : ℝ) (t : ℝ)) : A u ∈ Icc (0 : ℝ) 1 := by
    have heq : A u = (u - s) / L := by dsimp only [A]; ring
    rw [heq]
    exact ⟨div_nonneg (sub_nonneg.mpr hu.1) hL.le,
      (div_le_one hL).mpr (sub_le_sub_right hu.2 _)⟩
  have hext (u : ℝ) (hu : u ∈ Icc (s : ℝ) (t : ℝ)) :
      γ.extend u = (γ.subpath s t).extend (A u) := by
    have huI : u ∈ Icc (0 : ℝ) 1 :=
      ⟨s.property.1.trans hu.1, hu.2.trans t.property.2⟩
    rw [γ.extend_apply huI, Path.extend_apply _ (hA u hu)]
    change γ ⟨u, huI⟩ = γ (Icc.convexComb s t ⟨A u, hA u hu⟩)
    congr 1
    apply Subtype.ext
    rw [Icc.coe_convexComb]
    dsimp only [A, L]
    field_simp [hLne]
    ring
  have h := s25i_transport (q := q) (γ.subpath s t) γ
    (l := 1 / L) (m := -(s : ℝ) / L)
    (x := (s : ℝ)) (y := (t : ℝ)) (one_div_pos.mpr hL) hst.le hext
  have h0 : 1 / L * (s : ℝ) + -(s : ℝ) / L = 0 := by ring
  have h1 : 1 / L * (t : ℝ) + -(s : ℝ) / L = 1 := by
    dsimp only [L]
    field_simp [hLne]
    ring
  simpa only [h0, h1, phiLengthPath] using h

private theorem quadratic_lengthOn_same {q : S → ℂ → ℂ} {a b : S}
    (γ : Path a b) (s : ℝ) : phiLengthOn q γ s s = 0 := by
  apply le_antisymm _ zero_le
  unfold phiLengthOn
  refine iInf_le_of_le 0 (iInf_le_of_le (fun _ => s)
    (iInf_le_of_le Fin.elim0 (iInf_le_of_le ?_ ?_)))
  · exact ⟨rfl, rfl, monotone_const, fun i => Fin.elim0 i⟩
  · simp

/-- In one original minimizing parameter neighborhood, every increasing
subpath is a finite minimum among all paths with its actual endpoints. -/
theorem quadratic_localGeodesic_local_subpath_minimum
    [IsManifold 𝓘(ℂ) ω S] {q : S → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {a b : S} (γ : Path a b) (hgeo : IsPhiGeodesicRS q γ) (v : unitInterval) :
    ∃ U : Set unitInterval, IsOpen U ∧ v ∈ U ∧
      ∀ s ∈ U, ∀ t ∈ U, s < t →
        phiLengthPath q (γ.subpath s t) < ⊤ ∧
        ∀ η : Path (γ s) (γ t),
          phiLengthPath q (γ.subpath s t) ≤ phiLengthPath q η := by
  obtain ⟨ε, hε, hshort⟩ := hgeo (v : ℝ) v.property
  obtain ⟨W, hW, _, C, _, hupper⟩ := s25s_chart_upper hq (γ v)
  let U : Set unitInterval :=
    (Subtype.val ⁻¹' Ioo ((v : ℝ) - ε) ((v : ℝ) + ε)) ∩ γ ⁻¹' interior W
  have hU : IsOpen U := (isOpen_Ioo.preimage continuous_subtype_val).inter
    (isOpen_interior.preimage γ.continuous)
  have hv : v ∈ U :=
    ⟨⟨by linarith, by linarith⟩, mem_interior_iff_mem_nhds.mpr hW⟩
  refine ⟨U, hU, hv, ?_⟩
  intro s hs t ht hst
  have hlength := quadratic_subpath_length_le (q := q) γ s t hst
  have hdist : phiLengthOn q γ (s : ℝ) (t : ℝ) = phiDistRS q (γ s) (γ t) := by
    simpa only [γ.extend_apply s.property, γ.extend_apply t.property] using
      hshort (s : ℝ) s.property (t : ℝ) t.property hs.1.1 hst ht.1.2
  have hfinite : phiDistRS q (γ s) (γ t) < ⊤ :=
    (hupper _ (interior_subset hs.2) _ (interior_subset ht.2)).trans_lt
      ENNReal.ofReal_lt_top
  refine ⟨(hlength.trans_eq hdist).trans_lt hfinite, ?_⟩
  intro η
  exact (hlength.trans_eq hdist).trans (iInf_le _ η)

/-- Every actual local quadratic geodesic has a finite increasing
subdivision into finite all-path minima, with its original clock unchanged. -/
theorem quadratic_localGeodesic_finite_minimum_subdivision
    [IsManifold 𝓘(ℂ) ω S] {q : S → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {a b : S} (γ : Path a b) (hgeo : IsPhiGeodesicRS q γ) :
    ∃ (n : ℕ) (τ : Fin (n + 2) → unitInterval),
      τ 0 = 0 ∧ τ (Fin.last (n + 1)) = 1 ∧ StrictMono τ ∧
      ∀ i : Fin (n + 1),
        phiLengthPath q (γ.subpath (τ i.castSucc) (τ i.succ)) < ⊤ ∧
        ∀ η : Path (γ (τ i.castSucc)) (γ (τ i.succ)),
          phiLengthPath q (γ.subpath (τ i.castSucc) (τ i.succ)) ≤
            phiLengthPath q η := by
  classical
  choose U hU hv hmin using quadratic_localGeodesic_local_subpath_minimum hq γ hgeo
  have hcover : (univ : Set unitInterval) ⊆ ⋃ v, U v := by
    intro v _
    exact mem_iUnion.mpr ⟨v, hv v⟩
  obtain ⟨r, hr, hsmall⟩ := lebesgue_number_lemma_of_metric
    (isCompact_univ : IsCompact (univ : Set unitInterval)) hU hcover
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
  let d : ℝ := (n : ℝ) + 1
  have hd : 0 < d := by dsimp only [d]; positivity
  have hmesh : 1 / d < r := by
    have hnr : 1 / r < d := by dsimp only [d]; linarith only [hn]
    have hrd : 1 < d * r := (div_lt_iff₀ hr).mp hnr
    exact (div_lt_iff₀ hd).mpr (by simpa only [mul_comm] using hrd)
  let τ : Fin (n + 2) → unitInterval := fun i => ⟨(i.val : ℝ) / d, by
    have hi : i.val ≤ n + 1 := by have := i.isLt; omega
    have hiR : (i.val : ℝ) ≤ d := by dsimp only [d]; exact_mod_cast hi
    exact ⟨div_nonneg (Nat.cast_nonneg _) hd.le, (div_le_one hd).mpr hiR⟩⟩
  have hτ : StrictMono τ := by
    intro i j hij
    change (i.val : ℝ) / d < (j.val : ℝ) / d
    exact div_lt_div_of_pos_right (by exact_mod_cast hij) hd
  have hτ0 : τ 0 = 0 := by apply Subtype.ext; simp [τ]
  have hτ1 : τ (Fin.last (n + 1)) = 1 := by
    apply Subtype.ext
    change ((n + 1 : ℕ) : ℝ) / d = 1
    simpa only [Nat.cast_add, Nat.cast_one, d] using div_self hd.ne'
  refine ⟨n, τ, hτ0, hτ1, hτ, ?_⟩
  intro i
  obtain ⟨v, hvball⟩ := hsmall (τ i.castSucc) (mem_univ _)
  have hleft : τ i.castSucc ∈ U v := hvball (mem_ball_self hr)
  have hright : τ i.succ ∈ U v := by
    apply hvball
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
    have hstep : ((τ i.succ : unitInterval) : ℝ) - τ i.castSucc = 1 / d := by
      simp only [τ, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [hstep, abs_of_pos (one_div_pos.mpr hd)]
    exact hmesh
  exact hmin v _ hleft _ hright (hτ (by change i.val < i.val + 1; omega))

/-- Every actual local quadratic geodesic has finite original length.
This follows by a finite local-minimum subdivision, before global uniqueness. -/
theorem quadratic_localGeodesic_length_lt_top
    [IsManifold 𝓘(ℂ) ω S] {q : S → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {a b : S} (γ : Path a b) (hgeo : IsPhiGeodesicRS q γ) :
    phiLengthPath q γ < ⊤ := by
  obtain ⟨n, τ, hτ0, hτ1, hτ, hpieces⟩ :=
    quadratic_localGeodesic_finite_minimum_subdivision hq γ hgeo
  have hpiece (i : Fin (n + 1)) :
      phiLengthOn q γ (τ i.castSucc : ℝ) (τ i.succ : ℝ) < ⊤ := by
    rw [← quadratic_subpath_length_eq γ (τ i.castSucc) (τ i.succ)
      (hτ (by change i.val < i.val + 1; omega))]
    exact (hpieces i).1
  have hfinite (j : Fin (n + 2)) : phiLengthOn q γ 0 (τ j : ℝ) < ⊤ := by
    induction j using Fin.induction with
    | zero =>
      rw [hτ0, Set.Icc.coe_zero, quadratic_lengthOn_same]
      exact ENNReal.zero_lt_top
    | succ i ih =>
      have hbound := s25i_split_le (q := q) γ
        (x := 0) (y := (τ i.castSucc : ℝ)) (z := (τ i.succ : ℝ))
        (τ i.castSucc).property.1 (hτ.monotone (by change i.val ≤ i.val + 1; omega))
      exact hbound.trans_lt (ENNReal.add_lt_top.mpr ⟨ih, hpiece i⟩)
  have h := hfinite (Fin.last (n + 1))
  simpa only [hτ1, Set.Icc.coe_one, phiLengthPath] using h

end LowDimensionalTopology.Geometry.Teichmuller
