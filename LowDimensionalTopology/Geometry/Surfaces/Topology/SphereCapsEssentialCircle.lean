/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.Topology.SphereCapsSeparatingCircle
public import LowDimensionalTopology.Geometry.Surfaces.Topology.SphereCapNonperipheralCircle

/-!
# A genuine essential nonperipheral circle in a sphere with at least four caps

The unchanged region contains the whole cap complement and misses one given
point in each genuine cap. The produced actual embedded circle avoids all
whole caps. Every possible Jordan disc it bounds contains two different
missing cap points, so the original Jordan--Epstein theorem proves both its
essentiality in the same region and the impossibility of a free homotopy to
any loop whose image lies in one cap.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology

namespace LowDimensionalTopology.Geometry.Surfaces
open GraphMinor.Surface

/-- At least four genuine spherical caps force an actual essential circle
in the given unchanged region, outside every cap free homotopy class. The
region may include cap collars: only the specified cap points are missing. -/
theorem sphere_caps_exists_essential_nonperipheral_circle
    {S : Type} [TopologicalSpace S]
    (hS : IsClosedSurface S) (hsphere : IsSphere S)
    {n : ℕ} (hn : 4 ≤ n) (A : Fin n → Set S)
    (hA : ∀ i, IsClosedDisc (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (p : Fin n → S) (hp : ∀ i, p i ∈ A i)
    (Z : Set S) (hZ : (⋃ i, A i)ᶜ ⊆ Z) (hmiss : ∀ i, p i ∉ Z) :
    ∃ c : EssentialSimpleCircle Z,
      range ((ContinuousMap.subtypeVal Z).comp c.val) ⊆ (⋃ i, A i)ᶜ ∧
      ∀ (j : Fin n) (g : C(Circle, Z)),
        (∀ z, (g z).val ∈ A j) → ¬ c.val.Homotopic g := by
  let := hS.2.1
  let eS := Classical.choice hsphere
  let : ConnectedSpace S := eS.symm.surjective.connectedSpace eS.symm.continuous
  obtain ⟨f, hf, havoid, _hJordan, hsides⟩ :=
    sphere_caps_exists_separating_circle_in_region hS hsphere hn A hA hdis p hp Z hZ
  have hessential : ¬ f.Nullhomotopic := by
    apply simpleCircle_not_nullhomotopic_of_no_disc hS f hf
    intro D hD hbD hDZ
    obtain ⟨i, _j, _hij, hi, _hj⟩ := hsides D hD hbD
    exact hmiss i (hDZ hi)
  refine ⟨⟨f, hf, hessential⟩, havoid, ?_⟩
  intro j g hg
  exact simpleCircle_not_homotopic_into_cap hS A hA hdis p hp hmiss f hf hsides j g hg

end LowDimensionalTopology.Geometry.Surfaces
