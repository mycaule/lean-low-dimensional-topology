/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.ProjectiveSpectrumClosure

/-! Separation in the original quotient topology of nonnegative projective spectra. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Surfaces


variable {X : Type} [TopologicalSpace X]
local notation "A₀" => EssentialSimpleFreeClass X
local notation "N₀" => NonnegativeSpectrum X
local notation "V₀" => NonzeroNonnegativeSpectrum X
local notation "P₀" => ProjectiveNonnegativeSpectrum X
local notation "π" => projectivizeNonnegativeSpectrum (X := X)

theorem positive_coordinate (f : V₀) : ∃ a, 0 < (f.val a : ℝ) := by
  by_contra! h
  exact f.property (funext fun a => Subtype.ext ((h a).antisymm (f.val a).property))

theorem projectivize_eq_iff_cross_products (f g : V₀) :
    π f = π g ↔ ∀ a b, (f.val a : ℝ) * g.val b = (g.val a : ℝ) * f.val b := by
  rw [projectivizeNonnegativeSpectrum_eq_iff]
  constructor
  · rintro ⟨c, _, h⟩ a b
    rw [h a, h b]
    ring
  intro h
  obtain ⟨a, ha⟩ := positive_coordinate f
  obtain ⟨b, hb⟩ := positive_coordinate g
  have hg : 0 < (g.val a : ℝ) :=
    pos_of_mul_pos_left ((h a b) ▸ mul_pos ha hb) (f.val b).property
  refine ⟨(f.val a : ℝ) / g.val a, div_pos ha hg, fun t => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hg.ne', h t, mul_comm]

instance projectiveNonnegativeSpectrum_t2Space : T2Space (P₀) := by
  apply t2_iff_isClosed_diagonal.mpr
  have hq := isQuotientMap_projectivizeNonnegativeSpectrum (X := X)
  have ho := isOpenMap_projectivizeNonnegativeSpectrum (X := X)
  let T (a b : A₀) : Set ((V₀) × V₀) :=
    {z | (z.1.val a : ℝ) * z.2.val b = (z.2.val a : ℝ) * z.1.val b}
  have he : Prod.map π π ⁻¹' (diagonal (P₀)) = ⋂ a, ⋂ b, T a b := by
    ext z
    simp only [mem_preimage, mem_diagonal_iff, Prod.map_fst, Prod.map_snd,
      projectivize_eq_iff_cross_products, mem_iInter, T, mem_ofPred_eq]
  have hc : IsClosed (Prod.map π π ⁻¹' (diagonal (P₀))) := by
    rw [he]
    apply isClosed_iInter
    intro a
    apply isClosed_iInter
    intro b
    have ht (i : A₀) : Continuous (fun v : V₀ => (v.val i : ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)
    exact isClosed_eq (((ht a).comp continuous_fst).mul ((ht b).comp continuous_snd))
      (((ht a).comp continuous_snd).mul ((ht b).comp continuous_fst))
  have hs : Function.Surjective (Prod.map π π) := hq.surjective.prodMap hq.surjective
  have hop := (ho.prodMap ho) _ hc.isOpen_compl
  rw [← preimage_compl, image_preimage_eq _ hs] at hop
  exact isOpen_compl_iff.mp hop

end LowDimensionalTopology.Geometry.Surfaces
