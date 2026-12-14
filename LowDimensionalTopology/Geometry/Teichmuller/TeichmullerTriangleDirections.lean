module

public import LowDimensionalTopology.Geometry.Teichmuller.PositiveMarkedTeichmullerMaps
public import LowDimensionalTopology.Geometry.Teichmuller.TeichmullerCompositionDirections

/-! Triangle equality preserves the actual initial extremal direction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace LowDimensionalTopology.Geometry.Teichmuller
open LiZhongQC
universe u
variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  [T2Space X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X] [CompactSpace X]

omit [T2Space X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X] [CompactSpace X] in
theorem marking_compatible_homotopic {m n : MarkedRS X}
    {f g : m.X.carrier ≃ₜ n.X.carrier}
    (hf : ContinuousMap.Homotopic ((m.marking.trans f : X ≃ₜ n.X.carrier) : C(X, n.X.carrier))
      (n.marking : C(X, n.X.carrier)))
    (hg : ContinuousMap.Homotopic ((m.marking.trans g : X ≃ₜ n.X.carrier) : C(X, n.X.carrier))
      (n.marking : C(X, n.X.carrier))) :
    ContinuousMap.Homotopic (f : C(m.X.carrier, n.X.carrier)) (g : C(m.X.carrier, n.X.carrier)) := by
  have hh := (hf.trans hg.symm).comp
    (ContinuousMap.Homotopic.refl (m.marking.symm : C(m.X.carrier, X)))
  have he (G : m.X.carrier ≃ₜ n.X.carrier) :
      ((m.marking.trans G : X ≃ₜ n.X.carrier) : C(X, n.X.carrier)).comp
        (m.marking.symm : C(m.X.carrier, X)) = (G : C(m.X.carrier, n.X.carrier)) := by
    ext x
    exact congrArg G (m.marking.apply_symm_apply x)
  simpa only [he] using hh

/-- The unique extremal for the long side of a metric equality triangle is the
actual composition of its two short-side extremals, and its initial differential
is a positive multiple of the first short side's differential. -/
theorem PositiveMarkedTeichmullerMap.product_of_triangle_with
    {g : ℕ} (hg : 1 < g) (hX : HasGenus X g)
    {m n o : MarkedRS X}
    (F : PositiveMarkedTeichmullerMap m n) (G : PositiveMarkedTeichmullerMap n o)
    (H : PositiveMarkedTeichmullerMap m o)
    (htriangle : QCBookMetric.bookDistance (Quot.mk _ m) (Quot.mk _ n) +
      QCBookMetric.bookDistance (Quot.mk _ n) (Quot.mk _ o) =
        QCBookMetric.bookDistance (Quot.mk _ m) (Quot.mk _ o)) :
    H.map = F.map.trans G.map ∧
      H.parameter = (F.parameter + G.parameter) / (1 + F.parameter * G.parameter) ∧
      ∃ d : ℝ, 0 < d ∧ H.initial = (d : ℂ) • F.initial := by
  have hlog : Real.log H.factor = Real.log F.factor + Real.log G.factor := by
    rw [← H.distance hg hX, ← F.distance hg hX, ← G.distance hg hX]
    exact htriangle.symm
  have hfactor : H.factor = F.factor * G.factor := by
    apply Real.log_injOn_pos H.factor_pos (mul_pos F.factor_pos G.factor_pos)
    rw [Real.log_mul F.factor_pos.ne' G.factor_pos.ne']
    exact hlog
  have hprodmark : ContinuousMap.Homotopic
      ((m.marking.trans (F.map.trans G.map) : X ≃ₜ o.X.carrier) : C(X, o.X.carrier))
      (o.marking : C(X, o.X.carrier)) := by
    have hh := (ContinuousMap.Homotopic.refl (G.map : C(n.X.carrier, o.X.carrier))).comp F.compatible
    have hh' : ContinuousMap.Homotopic
        ((m.marking.trans (F.map.trans G.map) : X ≃ₜ o.X.carrier) : C(X, o.X.carrier))
        ((n.marking.trans G.map : X ≃ₜ o.X.carrier) : C(X, o.X.carrier)) := by
      simpa only [coe_homeomorph_trans, ContinuousMap.comp_assoc] using hh
    exact hh'.trans G.compatible
  have hFqc : IsKQCRS F.map F.factor :=
    s29_m_isKQCRS_of_le F.isTeich.qc F.one_le_factor F.maxDilatation.le
  have hGqc : IsKQCRS G.map G.factor :=
    s29_m_isKQCRS_of_le G.isTeich.qc G.one_le_factor G.maxDilatation.le
  have hprodqc := (eq23_4 hFqc hGqc).1
  have hhom := marking_compatible_homotopic H.compatible hprodmark
  obtain ⟨hlower, hrigid⟩ := thm26_2_uniqueness hg
    (hasGenus_of_homeomorph hX m.marking) (hasGenus_of_homeomorph hX o.marking)
    H.isTeich ⟨_, hprodqc⟩ hhom
  have hmax : maxDilatationRS (F.map.trans G.map) = ENNReal.ofReal H.factor := by
    apply le_antisymm
    · rw [hfactor]
      exact maxDilatationRS_le hprodqc
    · exact hlower
  have hmap : F.map.trans G.map = H.map := Homeomorph.ext fun x => congrFun (hrigid hmax) x
  have hH : IsTeichmullerMap (F.map.trans G.map) H.initial H.terminal H.parameter := by
    rw [hmap]
    exact H.isTeich
  have hpar : H.parameter = (F.parameter + G.parameter) / (1 + F.parameter * G.parameter) := by
    have hcross : (1 + H.parameter) * ((1 - F.parameter) * (1 - G.parameter)) =
        ((1 + F.parameter) * (1 + G.parameter)) * (1 - H.parameter) := by
      have hk := hfactor
      change (1 + H.parameter) / (1 - H.parameter) =
        ((1 + F.parameter) / (1 - F.parameter)) * ((1 + G.parameter) / (1 - G.parameter)) at hk
      rw [div_mul_div_comm] at hk
      exact (div_eq_div_iff (sub_pos.mpr H.isTeich.k_lt_one).ne'
        (mul_ne_zero (sub_pos.mpr F.isTeich.k_lt_one).ne'
          (sub_pos.mpr G.isTeich.k_lt_one).ne')).mp hk
    apply (eq_div_iff (ne_of_gt (by linarith [mul_pos F.parameter_pos G.parameter_pos]))).mpr
    linear_combination (1 / 2) * hcross
  obtain ⟨d, hd, hdir⟩ := teichmullerComposition_initial_proportional
    F.isTeich G.isTeich hH F.parameter_pos G.parameter_pos hpar
  exact ⟨hmap.symm, hpar, d, hd, hdir⟩

/-- Triangle equality supplies the long-side extremal and its actual factorization. -/
theorem PositiveMarkedTeichmullerMap.product_of_triangle
    {g : ℕ} (hg : 1 < g) (hX : HasGenus X g)
    {m n o : MarkedRS X}
    (F : PositiveMarkedTeichmullerMap m n) (G : PositiveMarkedTeichmullerMap n o)
    (hne : (Quot.mk _ m : TeichSpace X) ≠ Quot.mk _ o)
    (htriangle : QCBookMetric.bookDistance (Quot.mk _ m) (Quot.mk _ n) +
      QCBookMetric.bookDistance (Quot.mk _ n) (Quot.mk _ o) =
        QCBookMetric.bookDistance (Quot.mk _ m) (Quot.mk _ o)) :
    ∃ H : PositiveMarkedTeichmullerMap m o,
      H.map = F.map.trans G.map ∧
      H.parameter = (F.parameter + G.parameter) / (1 + F.parameter * G.parameter) ∧
      ∃ d : ℝ, 0 < d ∧ H.initial = (d : ℂ) • F.initial := by
  obtain ⟨H⟩ := PositiveMarkedTeichmullerMap.exists_of_ne hg hX m o hne
  exact ⟨H, F.product_of_triangle_with hg hX G H htriangle⟩

end LowDimensionalTopology.Geometry.Teichmuller
