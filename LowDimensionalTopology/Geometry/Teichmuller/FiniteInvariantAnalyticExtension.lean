/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariantAnalyticDescent
public import LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariantQuotientOpenDomain

/-! Extension of invariant holomorphic functions to open subsets of the ambient coordinate space. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant

open MvPolynomial
variable {d m : ℕ}
local notation "E" => Fin d → ℂ
local notation "A" => Fin m → ℂ
local notation "P" => MvPolynomial (Fin d) ℂ

variable (K : Subgroup ((Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ))) [Fintype K]
variable (gen : Fin m → invariantAlgebra K)
local notation "a" => coordinates K gen

theorem invariant_extension (hgen : Function.Surjective (aeval (R := ℂ) gen))
    (T : Set E) (hT : IsOpen T) (hinv : ∀ g : K, MapsTo g.val T T)
    (f : E → ℂ) (hf : AnalyticOnNhd ℂ f T) (he : ∀ g : K, ∀ y ∈ T, f (g.val y) = f y)
    (x : E) (hx : x ∈ T) (hrel : HasOrbitRelations K gen x)
    (W : Set A) (hW : IsOpen W) (hw : a x ∈ W) :
    ∃ (B : Set A) (H : A → ℂ),
      IsOpen B ∧ B ⊆ W ∧ a x ∈ B ∧ AnalyticOnNhd ℂ H B ∧
      ∀ y ∈ T, a y ∈ B → H (a y) = f y := by
  obtain ⟨J, hJ, hj⟩ := invariant_factorsAt K gen hgen x hrel f (hf x hx)
    ((hT.eventually_mem hx).mono fun y hy g => he g y hy)
  let H (z : A) := J (z - a x)
  have hH : AnalyticAt ℂ H (a x) :=
    hJ.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self _)
  let U := interior {y : E | H (a y) = f y}
  have hu (g : K) : g.val x ∈ U := by
    apply mem_interior_iff_mem_nhds.mpr
    have hc : Tendsto g.val.symm (𝓝 (g.val x)) (𝓝 x) := by
      simpa using g.val.symm.continuous.continuousAt (x := g.val x) |>.tendsto
    filter_upwards [hc.eventually hj, hT.mem_nhds (hinv g hx)] with y hy hy'
    have ha : a (g.val.symm y) = a y := coordinates_orbit K gen g⁻¹ y
    have hb : f (g.val.symm y) = f y := he g⁻¹ y hy'
    rw [ha, hb] at hy
    exact hy.symm
  let D := a '' Uᶜ
  have hd : IsClosed D :=
    (coordinates_isProperMap K gen hgen).isClosedMap _ isOpen_interior.isClosed_compl
  have hnot : a x ∉ D := by
    rintro ⟨y, hy, hy'⟩
    obtain ⟨g, rfl⟩ := (coordinates_eq_iff_orbit K gen hgen x y).mp hy'.symm
    exact hy (hu g)
  let V := interior {z | AnalyticAt ℂ H z}
  refine ⟨W ∩ V ∩ Dᶜ, H, (hW.inter isOpen_interior).inter hd.isOpen_compl,
    fun _ h => h.1.1, ⟨⟨hw, mem_interior_iff_mem_nhds.mpr hH.eventually_analyticAt⟩, hnot⟩,
    fun _ h => interior_subset h.1.2, ?_⟩
  intro y _ hy
  have hy' : y ∈ U := by
    by_contra h
    exact hy.2 (mem_image_of_mem a h)
  exact interior_subset hy'

end LowDimensionalTopology.Geometry.Teichmuller.FiniteInvariant
