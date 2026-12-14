/-
Copyright (c) 2026 The gpt-lean-low-dimensional-topology authors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The gpt-lean-low-dimensional-topology authors
-/
module
public import LowDimensionalTopology.Geometry.Hyperbolic.Reflection.AnnularOriginalParameterRigidity

/-!
# Unique strict annular parameters for prescribed original cuff lengths

Every positive ordered triple of literal full original BV lengths has one
strict normalized annular parameter triple. Its actual original full-period
cuffs, covering words, simplicity and complete frontier census are produced
by the original prescribed-pants theorem. The book order is explicitly
permuted into the unchanged raw `(01,20,12)` word order.

Uniqueness concerns this normalized annular family; arbitrary original pants
still require their own peripheral identification and normalization.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane ENNReal
namespace LowDimensionalTopology.Geometry.Hyperbolic
open Fuchsian Surfaces

/-- A strict normalized parameter triple with actual full-period original
cuffs of the specified raw-word lengths. Their whole images give the full
original boundary-component census, not just three unrelated loops. -/
def HasOriginalAnnularCuffLengths (a : Fin 3 → ℝ) (t : ℝ × ℝ × ℝ) : Prop :=
  ∃ hE : 1 < t.1, ∃ hr : 0 < t.2.1,
    ∃ hin : 1 + t.2.1 < t.2.2, ∃ hout : t.2.2 + t.2.1 < t.1,
    let D := (annularPairReflectionHalfPlaneData t.1 t.2.1 t.2.2 hE hr hin hout).cayleyData
    let M := threeBoundaryQuotientModel D
      (annularPairReflectionDiscGroup_noElliptic t.1 t.2.1 t.2.2 hE hr hin hout)
    ∃ q : Fin 3 → OriginalClosedGeodesic M,
      (∀ i, LiZhongQC.Covers M.halfPlaneCover
          (annularPeripheralMatrix t.1 t.2.1 t.2.2 (zero_lt_one.trans hE) hr i) (q i).toLoop ∧
        Function.Injective ((q i).periodic.lift : AddCircle (1 : ℝ) → MobiusDomainQuotient D.domain) ∧
        (q i).length = ENNReal.ofReal (a i)) ∧
      Function.Injective (fun i => range (q i).curve) ∧
      range (fun i => range (q i).curve) =
        {T | ∃ z ∈ frontier (threeBoundaryOpenCore D
          (annularPairReflectionDiscGroup_nonElementary t.1 t.2.1 t.2.2 hE hr hin)),
          connectedComponentIn (frontier (threeBoundaryOpenCore D
            (annularPairReflectionDiscGroup_nonElementary t.1 t.2.1 t.2.2 hE hr hin))) z = T}

/-- Each ordered positive triple of complete original BV lengths determines
one and only one strict original annular parameter triple. The actual cuffs,
covering words, simplicity and entire frontier census are part of the conclusion.
This classifies the normalized annular family, not arbitrary original pants. -/
theorem existsUnique_prescribed_original_annular_parameters
    (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
    ∃! t : ℝ × ℝ × ℝ, HasOriginalAnnularCuffLengths a t := by
  obtain ⟨E, r, x, hE, hr, hin, hout, q, _hP, _hcompact, hq, hinj, hall⟩ :=
    exists_prescribed_original_annular_pants_unconditional
      (a 0) (a 2) (a 1) (ha 0) (ha 2) (ha 1)
  let D := (annularPairReflectionHalfPlaneData E r x hE hr hin hout).cayleyData
  let M := threeBoundaryQuotientModel D
    (annularPairReflectionDiscGroup_noElliptic E r x hE hr hin hout)
  let e : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let qraw : Fin 3 → OriginalClosedGeodesic M := fun i => q (e i)
  have hraw (i : Fin 3) : LiZhongQC.Covers (M).halfPlaneCover
      (annularPeripheralMatrix E r x (zero_lt_one.trans hE) hr i) (qraw i).toLoop ∧
      Function.Injective ((qraw i).periodic.lift : AddCircle (1 : ℝ) → MobiusDomainQuotient (D).domain) ∧
      (qraw i).length = ENNReal.ofReal (a i) := by
    fin_cases i
    · simpa [qraw, e, Equiv.swap_apply_def] using hq 0
    · simpa [qraw, e, Equiv.swap_apply_def] using hq 2
    · simpa [qraw, e, Equiv.swap_apply_def] using hq 1
  have hmodel : HasOriginalAnnularCuffLengths a (E, r, x) := by
    refine ⟨hE, hr, hin, hout, qraw, hraw, hinj.comp e.injective, ?_⟩
    exact (e.surjective.range_comp (fun i => range (q i).curve)).trans hall
  refine ⟨(E, r, x), hmodel, ?_⟩
  rintro ⟨F, s, y⟩ hother
  obtain ⟨hF, hs, hiny, houty, p, hp, _hpinj, _hpall⟩ := hother
  have hlen (i : Fin 3) : (qraw i).length = (p i).length :=
    (hraw i).2.2.trans (hp i).2.2.symm
  obtain ⟨hEF, hrs, hxy⟩ := annular_parameters_eq_of_original_cuff_lengths
    E r x F s y hE hr hin hout hF hs hiny houty qraw p
      (fun i => (hraw i).1) (fun i => (hp i).1) hlen
  exact Prod.ext hEF.symm (Prod.ext hrs.symm hxy.symm)

end LowDimensionalTopology.Geometry.Hyperbolic
