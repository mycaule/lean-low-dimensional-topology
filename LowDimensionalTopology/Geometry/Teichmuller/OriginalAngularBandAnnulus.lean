/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.OriginalAngularBandPoint
public import LowDimensionalTopology.Geometry.Teichmuller.OriginalFNThreeBlockData

/-! Descend the band to a closed annulus in the actual surface. Exact
cyclic fibers give injectivity, and its interior is the image of the open
angular band under the prescribed covering. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
open Surfaces Hyperbolic Fuchsian
local notation "Deck" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "Width" => Set.Ioo (0 : ℝ) (Real.pi / 2)

variable {X : Type} [TopologicalSpace X] [T2Space X]
    (p : ℍ → X) (s : ℝ) (hs : 0 < s)

local notation "θ" => canonicalBandWidth s hs
local notation "S" => hCanonicalRegion (hLogDilationSL s)

private theorem bandPoint_open_iff (r : ℝ) (u : I) :
    |Complex.arg (bandPoint θ s r u : ℂ) - Real.pi / 2| < (θ : ℝ) ↔
      0 < (u : ℝ) ∧ (u : ℝ) < 1 := by
  rw [bandPoint_arg, bandArg, abs_lt]
  have hp := (θ).property.1
  constructor <;> rintro ⟨ha, hb⟩
  · constructor
    · by_contra! h
      nlinarith
    · by_contra! h
      nlinarith
  · constructor <;> nlinarith

/-- The specified canonical strip descends to a single genuine closed
annular embedding with the exact full deck period. -/
theorem exists_full_period_annulus
    (hc : Continuous p) (ho : IsOpenMap p)
    (hf : ∀ z ∈ S, ∀ w ∈ S, p z = p w ↔ ∃ n : ℤ, w = hLogDilationSL (n * s) • z) :
    ∃ B : Circle × I → X, IsClosedEmbedding B ∧
      IsOpen (B '' {x | 0 < (x.2 : ℝ) ∧ (x.2 : ℝ) < 1}) ∧
      ∀ r u, B (Circle.exp r, u) = p (bandPoint θ s r u) := by
  let π : C(ℝ × I, Circle × I) := ⟨Prod.map Circle.exp id,
    Circle.exp.continuous.prodMap continuous_id⟩
  have hq : IsQuotientMap π :=
    (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.prodMap (Homeomorph.refl I).isOpenMap).isQuotientMap
      π.continuous (Circle.exp_surjective.prodMap Function.surjective_id)
  let f : C(ℝ × I, X) := ⟨fun x => p (bandPoint θ s x.1 x.2), hc.comp (continuous_bandPoint θ s)⟩
  have hmem (r : ℝ) (u : I) : bandPoint θ s r u ∈ S :=
    closedAngularBand_canonicalBandWidth_subset_hCanonicalRegion s hs (bandPoint_mem θ s r u)
  have hfac : Function.FactorsThrough f π := by
    rintro ⟨r, u⟩ ⟨t, v⟩ h
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp (congrArg Prod.fst h).symm
    have huv : u = v := congrArg Prod.snd h
    subst v
    exact (hf _ (hmem r u) _ (hmem t u)).mpr
      ⟨n, by rw [show t = r + n * (2 * Real.pi) from hn, bandPoint_turn]⟩
  let B := hq.lift f hfac
  have hB (r : ℝ) (u : I) : B (Circle.exp r, u) = p (bandPoint θ s r u) :=
    DFunLike.congr_fun (hq.lift_comp f hfac) (r, u)
  have hinj : Function.Injective B := by
    rintro ⟨a, u⟩ ⟨b, v⟩ h
    obtain ⟨r, rfl⟩ := Circle.exp_surjective a
    obtain ⟨t, rfl⟩ := Circle.exp_surjective b
    rw [hB, hB] at h
    obtain ⟨n, hn⟩ := (hf _ (hmem r u) _ (hmem t v)).mp h
    rw [← bandPoint_turn] at hn
    obtain ⟨he, hu⟩ := bandPoint_injective θ hs hn
    exact Prod.ext (Circle.exp_eq_exp.mpr ⟨n, he⟩).symm hu.symm
  refine ⟨B, B.continuous.isClosedEmbedding hinj, ?_, hB⟩
  let U : Set ℍ := {z | |Complex.arg (z : ℂ) - Real.pi / 2| < (θ : ℝ)}
  have harg : Continuous (fun z : ℍ => Complex.arg (z : ℂ)) :=
    continuous_iff_continuousAt.mpr fun z =>
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inr z.im_pos.ne'))).comp
        UpperHalfPlane.continuous_coe.continuousAt
  have hopen : IsOpen U := isOpen_lt (harg.sub continuous_const).abs continuous_const
  have he : B '' {x | 0 < (x.2 : ℝ) ∧ (x.2 : ℝ) < 1} = p '' U := by
    ext x
    constructor
    · rintro ⟨⟨a, u⟩, hu, rfl⟩
      obtain ⟨r, rfl⟩ := Circle.exp_surjective a
      exact ⟨_, (bandPoint_open_iff s hs r u).mpr hu, (hB r u).symm⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨r, u, rfl⟩ := exists_bandPoint θ hs z ((mem_closedAngularBand_iff θ z).mpr
        (le_of_lt (show |Complex.arg (z : ℂ) - Real.pi / 2| < (θ : ℝ) from hz)))
      exact ⟨(Circle.exp r, u), (bandPoint_open_iff s hs r u).mp hz, hB r u⟩
  rw [he]
  exact ho _ hopen

end LowDimensionalTopology.Geometry.Teichmuller.AngularTwist
