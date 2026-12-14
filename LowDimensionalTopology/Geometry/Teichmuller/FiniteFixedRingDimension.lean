module

public import LowDimensionalTopology.Geometry.Teichmuller.FiniteFixedRingNormal

/-! Krull dimension of the actual finite-group fixed subring. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LowDimensionalTopology.Geometry.Teichmuller

/-- An injective integral extension has the same chains of prime ideals,
by incomparability in one direction and full going-up in the other. -/
theorem ringKrullDim_eq_of_faithful_integral
    (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [FaithfulSMul A B] [Algebra.IsIntegral A B] : ringKrullDim A = ringKrullDim B := by
  apply le_antisymm
  · change Order.krullDim (PrimeSpectrum A) ≤ Order.krullDim (PrimeSpectrum B)
    change (⨆ l : LTSeries (PrimeSpectrum A), (l.length : WithBot ℕ∞)) ≤ _
    refine iSup_le fun l => ?_
    let := l.head.2
    obtain ⟨P⟩ := (inferInstance : Nonempty (l.head.asIdeal.primesOver B))
    let := P.property.1
    let := P.property.2
    obtain ⟨L, hlen, _hhead, _hmap⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P.val
    rw [← hlen]
    exact Order.LTSeries.length_le_krullDim L
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap A B))
    intro P Q hPQ
    let := P.2
    exact Ideal.IsIntegral.under_lt_under hPQ

/-- The entire fixed-ring Krull dimension agrees with the source ring,
without Noetherianity, normality or invertibility assumptions. -/
theorem finiteFixedRing_ringKrullDim (G S : Type*) [Group G] [Finite G] [CommRing S]
    [MulSemiringAction G S] : ringKrullDim (FixedPoints.subring S G) = ringKrullDim S := by
  let := finiteFixedRing_isIntegral G S
  exact ringKrullDim_eq_of_faithful_integral (FixedPoints.subring S G) S

end LowDimensionalTopology.Geometry.Teichmuller
