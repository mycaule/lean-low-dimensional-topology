/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module

public import LowDimensionalTopology.Geometry.Teichmuller.ProjectiveDehnDynamics

/-! The literal projective orbit of a spectrum under orientation-preserving smooth changes of marking. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Topology Filter
open scoped ENNReal NNReal unitInterval
namespace LowDimensionalTopology.Geometry.Teichmuller
open Surfaces Surfaces.HandlePresentation

variable {X : Type} [TopologicalSpace X] (R : ClosedRiemannSurface X)
variable {g : ℕ} (hg : 2 ≤ g) (hgenus : R.HasGenus g)
variable {e : X ≃ₜ PolygonQuotient g}
variable (hA : Unproved.Teichmuller.CanonicalNormalizedModelsAvailable R
  (Nat.lt_of_succ_le hg) e)
variable (hAlt : ∀ m : MarkedRiemannSurface.{0, 0} R,
  Unproved.Teichmuller.CanonicalLastPairAxisAlternation (chosenCanonicalModel hA m))

variable (hGeom : Unproved.Surfaces.ClosedCurveIntersectionGeometry R hg hgenus)

local notation "A₀" => EssentialSimpleFreeClass X
local notation "ι" => geometricIntersectionNumber R hg hgenus hGeom

local notation "P₀" => ProjectiveNonnegativeSpectrum X
local notation "C₀" => frickeMarkedLengthSpectrumProjectiveClosure R hg hgenus hA hAlt
local notation "I₀" => frickeProjectiveMarkedLengthSpectrum R hg hgenus hA hAlt
local notation "B₀" => originalThurstonBoundary R hg hgenus hGeom
local notation "V₀" => NonzeroNonnegativeSpectrum X
local notation "W₀" => Ioi (0 : ℝ)
local notation "π₀" => projectivizeNonnegativeSpectrum (X := X)
local notation "L₀" => frickeMarkedLengthSpectrum R hg hgenus hA hAlt

local notation "J₀" => Fin (3 * g - 3)
local notation "L₁" => J₀ → EssentialSimpleCircle X

local notation "j₀" => projectiveIntersectionSpectrum R hg hgenus hGeom
open AngularTwist

/-- The original smooth positive orbit, regarded in the full projective product. -/
def smoothSpectrumOrbit (w : P₀) : Set (P₀) :=
  range (fun φ : OrientedSurfaceAut R => projectiveSpectrumHomeomorph φ.toHomeomorph w)

theorem self_mem_smoothSpectrumOrbit (w : P₀) : w ∈ smoothSpectrumOrbit R w := by
  obtain ⟨f, rfl⟩ := Quotient.exists_rep w
  refine ⟨1, ?_⟩
  apply congrArg π₀
  apply Subtype.ext
  funext b
  exact congrArg f.val (essentialSimpleFreeClassEquiv_refl_apply b)

theorem smoothSpectrumOrbitClosure_invariant (w : P₀) (φ : OrientedSurfaceAut R) :
    MapsTo (projectiveSpectrumHomeomorph φ.toHomeomorph)
      (closure (smoothSpectrumOrbit R w)) (closure (smoothSpectrumOrbit R w)) := by
  apply MapsTo.closure _ (projectiveSpectrumHomeomorph φ.toHomeomorph).continuous
  rintro _ ⟨ψ, rfl⟩
  refine ⟨φ * ψ, ?_⟩
  obtain ⟨f, rfl⟩ := Quotient.exists_rep w
  apply congrArg π₀
  apply Subtype.ext
  funext b
  exact congrArg f.val (essentialSimpleFreeClassEquiv_trans_apply
    φ.toHomeomorph.symm ψ.toHomeomorph.symm b)

theorem smoothSpectrumOrbitClosure_subset_originalThurstonBoundary
    {w : P₀} (hw : w ∈ B₀) : closure (smoothSpectrumOrbit R w) ⊆ B₀ := by
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨φ, rfl⟩
  change _ ∈ B₀
  rw [← projectiveSpectrumHomeomorph_image_originalThurstonBoundary R hg hgenus hGeom
    φ.toHomeomorph]
  exact mem_image_of_mem _ hw

include hg hgenus in
/-- All powers of a full twist about a representative of the prescribed
class are realized on the same original surface by positive smooth maps. -/
theorem exists_smooth_twist_powers (b : A₀) :
    ∃ (c : EssentialSimpleCircle X) (_ : c.freeClass = b)
      (A : Circle × I → X) (hA : IsClosedEmbedding A)
      (ho : IsOpen (A '' {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}))
      (a : I) (_ : 0 < (a : ℝ) ∧ (a : ℝ) < 1)
      (_ : range (fun z => A (z, a)) = range c.val) (φ : ℕ → OrientedSurfaceAut R),
      ∀ n, essentialSimpleFreeClassEquiv (dehnAmbientHomeomorph A hA ho ^ n) =
        essentialSimpleFreeClassEquiv (φ n).toHomeomorph := by
  let := R.compactSpace
  let := R.t2Space
  let M := (R.hyperbolicOfGenusGeTwo hg hgenus).model
  obtain ⟨d, rfl⟩ := Quotient.exists_rep b
  obtain ⟨q, hqfree, hq⟩ := simpleClosedGeodesicRepresentatives R g M hg hgenus d
  obtain ⟨c, hc, hcfree⟩ := q.exists_essentialSimpleCircle hq
  have hclass : c.freeClass = d.freeClass :=
    (c.freeClass_eq_iff d).mpr (Or.inl ((circleRepresentativeLoop_freelyHomotopic_iff _ _).mp
      (LiZhongQC.s30b_fh_trans hcfree (LiZhongQC.s30b_fh_symm hqfree))))
  obtain ⟨A, hA, hAo, hcore⟩ := q.exists_closed_annulus_circleParam hq
  have hAc : range (fun z => A (z, angularCoreHeight)) = range c.val := by
    rw [show (fun z => A (z, angularCoreHeight)) = q.circleParam from funext hcore,
      q.circleParam_range, hc]
  have ha : 0 < (angularCoreHeight : ℝ) ∧ (angularCoreHeight : ℝ) < 1 := by
    constructor <;> norm_num [angularCoreHeight]
  choose φ hφ using q.exists_oriented_smooth_dehn_pow R hg hgenus hq A hA hAo
    angularCoreHeight ha (hAc.trans hc)
  refine ⟨c, hclass, A, hA, hAo, angularCoreHeight, ha, hAc, φ, fun n => ?_⟩
  exact Equiv.ext (essentialSimpleFreeClassEquiv_apply_eq_of_homotopic (hφ n))

end LowDimensionalTopology.Geometry.Teichmuller
