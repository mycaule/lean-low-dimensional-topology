module

public import LowDimensionalTopology.Geometry.Surfaces.SpectrumCones
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Topology.Order.Compact

/-! Proper positive spectra with filling domination have compact finite-mass sublevels. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces

/-- Coordinate domination and the actual collar product give compact
finite filling-mass sublevels for a proper positive-spectrum map. The lower
coordinate bound is strictly positive, so the product box stays inside
the original positive spectrum space. -/
theorem isCompact_filling_positive_spectrum_sublevel
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : Y → PositiveSpectrum X) (hproper : IsProperMap f)
    (F : Finset (EssentialSimpleFreeClass X))
    (hdom : ∀ a, ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Y,
      (f y a : ℝ) ≤ C * ∑ b ∈ F, (f y b : ℝ))
    (hcross : ∀ a, ∃ b ∈ F, ∀ y : Y,
      1 ≤ Real.sinh ((f y a : ℝ) / 2) * Real.sinh ((f y b : ℝ) / 2))
    (B : ℝ) : IsCompact {y : Y | ∑ a ∈ F, (f y a : ℝ) ≤ B} := by
  classical
  let U := max B 1
  have hU : 0 < U := zero_lt_one.trans_le (le_max_right _ _)
  have hsU : 0 < Real.sinh (U / 2) := Real.sinh_pos_iff.mpr (half_pos hU)
  let δ := 2 * Real.arsinh (1 / Real.sinh (U / 2))
  have hδ : 0 < δ := mul_pos (by norm_num)
    (Real.arsinh_pos_iff.mpr (div_pos zero_lt_one hsU))
  choose C hC hbound using hdom
  let upper (a : EssentialSimpleFreeClass X) : Ioi (0 : ℝ) :=
    ⟨max δ (C a * U), hδ.trans_le (le_max_left _ _)⟩
  let K : Set (PositiveSpectrum X) :=
    {s | ∀ a, s a ∈ Icc (⟨δ, hδ⟩ : Ioi (0 : ℝ)) (upper a)}
  have hK : IsCompact K := by
    refine isCompact_pi_infinite (fun a => ?_)
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    have he : Subtype.val '' Icc (⟨δ, hδ⟩ : Ioi (0 : ℝ)) (upper a) =
        Icc δ (upper a).val := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, hδ.trans_le hx.1⟩, hx, rfl⟩
    rw [he]
    exact isCompact_Icc
  have hcompact : IsCompact (f ⁻¹' K) := hproper.isCompact_preimage hK
  have hclosed : IsClosed {y : Y | ∑ a ∈ F, (f y a : ℝ) ≤ B} :=
    isClosed_le (continuous_finsetSum F (fun a _ =>
      continuous_subtype_val.comp ((continuous_apply a).comp hproper.continuous))) continuous_const
  apply hcompact.of_isClosed_subset hclosed
  intro y hy
  change ∀ a, f y a ∈ Icc (⟨δ, hδ⟩ : Ioi (0 : ℝ)) (upper a)
  intro a
  have hsumU : (∑ b ∈ F, (f y b : ℝ)) ≤ U := hy.trans (le_max_left _ _)
  constructor
  · obtain ⟨b, hb, hprod⟩ := hcross a
    have hbU : (f y b : ℝ) ≤ U :=
      (Finset.single_le_sum (fun c _ => (f y c).property.le) hb).trans hsumU
    have hsinb : Real.sinh ((f y b : ℝ) / 2) ≤ Real.sinh (U / 2) :=
      Real.sinh_le_sinh.mpr (by linarith)
    have hsina : 0 ≤ Real.sinh ((f y a : ℝ) / 2) :=
      (Real.sinh_pos_iff.mpr (half_pos (show 0 < (f y a : ℝ) from (f y a).property))).le
    have hp : 1 ≤ Real.sinh ((f y a : ℝ) / 2) * Real.sinh (U / 2) :=
      (hprod y).trans (mul_le_mul_of_nonneg_left hsinb hsina)
    have hratio : 1 / Real.sinh (U / 2) ≤ Real.sinh ((f y a : ℝ) / 2) :=
      (div_le_iff₀ hsU).mpr hp
    have harcs : Real.arsinh (1 / Real.sinh (U / 2)) ≤ (f y a : ℝ) / 2 :=
      Real.sinh_le_sinh.mp (by rw [Real.sinh_arsinh]; exact hratio)
    change δ ≤ (f y a : ℝ)
    dsimp only [δ]
    linarith
  · change (f y a : ℝ) ≤ max δ (C a * U)
    exact ((hbound a y).trans (mul_le_mul_of_nonneg_left hsumU (hC a))).trans
      (le_max_right _ _)

end LowDimensionalTopology.Geometry.Surfaces
