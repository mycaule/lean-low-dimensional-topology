/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Surfaces.ProjectiveSpectrumHausdorff
public import Mathlib.Topology.Order.Lattice

/-! Normalize by the minimum of finitely many positive original spectrum
coordinates. This retains the radial parameter used in the original collar chart. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
namespace LowDimensionalTopology.Geometry.Surfaces

variable {X : Type} [TopologicalSpace X] {ι : Type*}
local notation "N₀" => NonnegativeSpectrum X
local notation "V₀" => NonzeroNonnegativeSpectrum X
local notation "P₀" => ProjectiveNonnegativeSpectrum X
local notation "π" => projectivizeNonnegativeSpectrum (X := X)

/-- The finite coordinate minimum, with no additive normalization constant. -/
def testMin (F : Finset ι) (hF : F.Nonempty) (a : ι → EssentialSimpleFreeClass X)
    (f : N₀) : ℝ := F.inf' hF (fun i => (f (a i) : ℝ))

variable (F : Finset ι) (hF : F.Nonempty) (a : ι → EssentialSimpleFreeClass X)

theorem continuous_testMin : Continuous (testMin F hF a) := by
  exact Continuous.finset_inf'_apply hF
    (fun i _ => continuous_subtype_val.comp (continuous_apply (a i)))

theorem lt_testMin_iff (f : N₀) (r : ℝ) :
    r < testMin F hF a f ↔ ∀ i ∈ F, r < (f (a i) : ℝ) :=
  Finset.lt_inf'_iff hF

theorem testMin_scale (c : Ioi (0 : ℝ)) (f : N₀) :
    testMin F hF a (scaleNonnegativeSpectrumPositive c f) = c.val * testMin F hF a f := by
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' hF (fun i => (f (a i) : ℝ))
  apply le_antisymm
  · calc
      testMin F hF a (scaleNonnegativeSpectrumPositive c f) ≤ c.val * (f (a j) : ℝ) :=
        Finset.inf'_le _ hj
      _ = c.val * testMin F hF a f := congrArg (c.val * ·) he.symm
  · apply Finset.le_inf'
    intro i hi
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hi) c.property.le

/-- The original cone region where all selected coordinates are positive. -/
def positiveFiniteSpectrumDomain : Set (V₀) :=
  {f | ∀ i ∈ F, 0 < (f.val (a i) : ℝ)}

/-- Its image in the original positive-scaling quotient. -/
def finiteSpectrumProjectiveDomain : Set (P₀) :=
  π '' positiveFiniteSpectrumDomain F a

theorem mem_positiveFiniteSpectrumDomain_iff (f : V₀) :
    f ∈ positiveFiniteSpectrumDomain F a ↔ 0 < testMin F hF a f.val :=
  (lt_testMin_iff F hF a f.val 0).symm

include hF in
theorem isOpen_positiveFiniteSpectrumDomain : IsOpen (positiveFiniteSpectrumDomain F a) := by
  have he : positiveFiniteSpectrumDomain F a = {f : V₀ | 0 < testMin F hF a f.val} := by
    ext f
    exact mem_positiveFiniteSpectrumDomain_iff F hF a f
  rw [he]
  exact isOpen_lt continuous_const ((continuous_testMin F hF a).comp continuous_subtype_val)

include hF in
theorem isOpen_finiteSpectrumProjectiveDomain : IsOpen (finiteSpectrumProjectiveDomain F a) :=
  isOpenMap_projectivizeNonnegativeSpectrum _ (isOpen_positiveFiniteSpectrumDomain F hF a)

theorem projectivize_preimage_finiteSpectrumProjectiveDomain :
    π ⁻¹' finiteSpectrumProjectiveDomain F a = positiveFiniteSpectrumDomain F a := by
  ext f
  constructor
  · rintro ⟨g, hg, he⟩ i hi
    obtain ⟨c, hc, hcoords⟩ := (projectivizeNonnegativeSpectrum_eq_iff f g).mp he.symm
    rw [hcoords (a i)]
    exact mul_pos hc (hg i hi)
  · intro hf
    exact ⟨f, hf, rfl⟩

/-- Reciprocal minimum normalization on the original positive coordinate region. -/
def normalizeFiniteSpectrum (f : positiveFiniteSpectrumDomain F a) : V₀ :=
  scaleNonzeroNonnegativeSpectrumPositive
    ⟨(testMin F hF a f.val.val)⁻¹,
      inv_pos.mpr ((mem_positiveFiniteSpectrumDomain_iff F hF a f.val).mp f.property)⟩ f.val

theorem testMin_normalizeFiniteSpectrum (f : positiveFiniteSpectrumDomain F a) :
    testMin F hF a (normalizeFiniteSpectrum F hF a f).val = 1 := by
  change testMin F hF a (scaleNonnegativeSpectrumPositive _ f.val.val) = 1
  rw [testMin_scale]
  exact inv_mul_cancel₀ (ne_of_gt ((mem_positiveFiniteSpectrumDomain_iff F hF a f.val).mp f.property))

theorem projectivize_normalizeFiniteSpectrum (f : positiveFiniteSpectrumDomain F a) :
    π (normalizeFiniteSpectrum F hF a f) = π f.val := by
  exact projectivize_nonzeroNonnegativeSpectrumScaleHomeomorph _ f.val

theorem normalizeFiniteSpectrum_mem (f : positiveFiniteSpectrumDomain F a) :
    normalizeFiniteSpectrum F hF a f ∈ positiveFiniteSpectrumDomain F a := by
  rw [mem_positiveFiniteSpectrumDomain_iff F hF a, testMin_normalizeFiniteSpectrum]
  exact zero_lt_one

/-- Normalization is independent of the representative of the positive ray. -/
theorem normalizeFiniteSpectrum_eq_of_projectivize_eq
    (f g : positiveFiniteSpectrumDomain F a) (h : π f.val = π g.val) :
    normalizeFiniteSpectrum F hF a f = normalizeFiniteSpectrum F hF a g := by
  obtain ⟨c, hc, hcoords⟩ := (projectivizeNonnegativeSpectrum_eq_iff f.val g.val).mp h
  have he : f.val.val = scaleNonnegativeSpectrumPositive ⟨c, hc⟩ g.val.val :=
    funext fun β => Subtype.ext (hcoords β)
  have hm : testMin F hF a f.val.val = c * testMin F hF a g.val.val := by
    rw [he, testMin_scale]
  apply Subtype.ext
  funext β
  apply Subtype.ext
  change (testMin F hF a f.val.val)⁻¹ * (f.val.val β : ℝ) =
    (testMin F hF a g.val.val)⁻¹ * (g.val.val β : ℝ)
  rw [hm, hcoords β]
  field_simp

theorem continuous_normalizeFiniteSpectrum :
    Continuous (normalizeFiniteSpectrum F hF a) := by
  have hm : Continuous (fun f : positiveFiniteSpectrumDomain F a => testMin F hF a f.val.val) :=
    (continuous_testMin F hF a).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hi := hm.inv₀ (fun f => ne_of_gt
    ((mem_positiveFiniteSpectrumDomain_iff F hF a f.val).mp f.property))
  apply Continuous.subtype_mk
  apply continuous_pi
  intro β
  exact (hi.mul (continuous_subtype_val.comp ((continuous_apply β).comp
    (continuous_subtype_val.comp continuous_subtype_val)))).subtype_mk _

/-- Choose an original representative only to define the invariant normalized value. -/
def finiteSpectrumRepresentative (w : finiteSpectrumProjectiveDomain F a) :
    positiveFiniteSpectrumDomain F a :=
  ⟨w.property.choose, w.property.choose_spec.1⟩

theorem projectivize_finiteSpectrumRepresentative (w : finiteSpectrumProjectiveDomain F a) :
    π (finiteSpectrumRepresentative F a w).val = w.val := w.property.choose_spec.2

/-- The unique representative having minimum selected coordinate equal to one. -/
def finiteSpectrumMinSection (w : finiteSpectrumProjectiveDomain F a) : V₀ :=
  normalizeFiniteSpectrum F hF a (finiteSpectrumRepresentative F a w)

theorem finiteSpectrumMinSection_eq_normalize (w : finiteSpectrumProjectiveDomain F a)
    (f : positiveFiniteSpectrumDomain F a) (h : π f.val = w.val) :
    finiteSpectrumMinSection F hF a w = normalizeFiniteSpectrum F hF a f :=
  normalizeFiniteSpectrum_eq_of_projectivize_eq F hF a _ _
    ((projectivize_finiteSpectrumRepresentative F a w).trans h.symm)

theorem testMin_finiteSpectrumMinSection (w : finiteSpectrumProjectiveDomain F a) :
    testMin F hF a (finiteSpectrumMinSection F hF a w).val = 1 :=
  testMin_normalizeFiniteSpectrum F hF a _

theorem projectivize_finiteSpectrumMinSection (w : finiteSpectrumProjectiveDomain F a) :
    π (finiteSpectrumMinSection F hF a w) = w.val :=
  (projectivize_normalizeFiniteSpectrum F hF a _).trans
    (projectivize_finiteSpectrumRepresentative F a w)

theorem finiteSpectrumMinSection_mem (w : finiteSpectrumProjectiveDomain F a) :
    finiteSpectrumMinSection F hF a w ∈ positiveFiniteSpectrumDomain F a :=
  normalizeFiniteSpectrum_mem F hF a _

theorem continuous_finiteSpectrumMinSection : Continuous (finiteSpectrumMinSection F hF a) := by
  let q := (finiteSpectrumProjectiveDomain F a).restrictPreimage π
  have hq : IsQuotientMap q := isQuotientMap_projectivizeNonnegativeSpectrum.restrictPreimage_isOpen
    (isOpen_finiteSpectrumProjectiveDomain F hF a)
  apply hq.continuous_iff.mpr
  let j : π ⁻¹' finiteSpectrumProjectiveDomain F a → positiveFiniteSpectrumDomain F a :=
    fun f => ⟨f.val, projectivize_preimage_finiteSpectrumProjectiveDomain F a ▸ f.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have he : finiteSpectrumMinSection F hF a ∘ q = normalizeFiniteSpectrum F hF a ∘ j := by
    funext f
    exact finiteSpectrumMinSection_eq_normalize F hF a (q f) (j f) rfl
  rw [he]
  exact (continuous_normalizeFiniteSpectrum F hF a).comp hj

end LowDimensionalTopology.Geometry.Surfaces
