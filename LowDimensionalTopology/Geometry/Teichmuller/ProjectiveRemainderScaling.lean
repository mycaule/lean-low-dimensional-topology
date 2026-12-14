/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.Topology.Order.Basic
public import LowDimensionalTopology.Geometry.Surfaces.ProjectiveSpectrumCompactness

/-! A finite proper mass forces the scaling factors on escaping rays to vanish. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
open scoped ENNReal NNReal
namespace LowDimensionalTopology.Geometry.Teichmuller

open Surfaces
variable {X : Type} [TopologicalSpace X]
local notation "A₀" => EssentialSimpleFreeClass X
local notation "V₀" => NonzeroNonnegativeSpectrum X
local notation "W₀" => Ioi (0 : ℝ)
local notation "π₀" => projectivizeNonnegativeSpectrum (X := X)
variable {Y : Type*} (f : Y → NonzeroNonnegativeSpectrum X)

/-- The lifted closure permits all representatives, even at a ray with zeros. -/
theorem mem_closure_scaled_range_iff (v : V₀) :
    v ∈ closure (range fun z : W₀ × Y =>
      scaleNonzeroNonnegativeSpectrumPositive z.1 (f z.2)) ↔
    π₀ v ∈ closure (range (π₀ ∘ f)) := by
  have h : π₀ ⁻¹' range (π₀ ∘ f) =
      range (fun z : W₀ × Y => scaleNonzeroNonnegativeSpectrumPositive z.1 (f z.2)) := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨a, ha, he⟩ := (projectivizeNonnegativeSpectrum_eq_iff x (f y)).mp hy.symm
      exact ⟨(⟨a, ha⟩, y), Subtype.ext (funext fun b => Subtype.ext (he b).symm)⟩
    · rintro ⟨⟨a, y⟩, rfl⟩
      exact ⟨y, ((projectivizeNonnegativeSpectrum_eq_iff _ (f y)).mpr
        ⟨a.val, a.property, fun _ => rfl⟩).symm⟩
  rw [← h, ← isOpenMap_projectivizeNonnegativeSpectrum.preimage_closure_eq_closure_preimage
    isQuotientMap_projectivizeNonnegativeSpectrum.continuous]
  rfl

/-- A projective limit outside the original image escapes every compact
mass sublevel. The mass of the rescaled vectors stays bounded. -/
theorem tendsto_zero_scale_of_compact_mass [TopologicalSpace Y] (F : Finset (A₀))
    (hc : ∀ b : ℝ, IsCompact {y : Y | testMass F id (f y).val ≤ b})
    (hf : Continuous (π₀ ∘ f))
    {v : V₀} (hv : π₀ v ∉ range (π₀ ∘ f))
    {l : Filter (W₀ × Y)}
    (hl : Tendsto (fun z : W₀ × Y => scaleNonzeroNonnegativeSpectrumPositive z.1 (f z.2))
      l (𝓝 v)) :
    Tendsto (fun z => z.1.val) l (𝓝 (0 : ℝ)) := by
  have hπ₀ : Tendsto (fun z : W₀ × Y => π₀ (f z.2)) l (𝓝 (π₀ v)) := by
    refine (isQuotientMap_projectivizeNonnegativeSpectrum.continuous.continuousAt.tendsto.comp
      hl).congr' (Eventually.of_forall fun z => ?_)
    exact (projectivizeNonnegativeSpectrum_eq_iff _ _).mpr
      ⟨z.1.val, z.1.property, fun _ => rfl⟩
  have hm : Tendsto (fun z : W₀ × Y => testMass F id (f z.2).val) l atTop := by
    apply Filter.tendsto_atTop.mpr
    intro b
    have ho := ((hc b).image hf).isClosed.isOpen_compl
    have hn : π₀ v ∈ ((π₀ ∘ f) '' {y | testMass F id (f y).val ≤ b})ᶜ :=
      fun h => hv (image_subset_range _ _ h)
    filter_upwards [hπ₀.eventually (ho.mem_nhds hn)] with z hz
    exact le_of_not_gt (fun h => hz (mem_image_of_mem _ (show testMass F id (f z.2).val ≤ b
      from h.le)))
  have hbound := ((continuous_testMass F id).comp continuous_subtype_val).continuousAt.tendsto.comp hl
  apply squeeze_zero' (Eventually.of_forall fun z => z.1.property.le) _
    (hm.const_div_atTop (testMass F id v.val + 1))
  filter_upwards [hm.eventually (eventually_gt_atTop 0),
    hbound.eventually_lt_const (lt_add_one _)] with z hz hle
  apply (le_div_iff₀ hz).mpr
  rw [← testMass_scale]
  exact hle.le

end LowDimensionalTopology.Geometry.Teichmuller
