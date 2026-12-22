import D5ActualCentralMcKayD5UpperOrbitActiveIndices
import D5ActualCentralMcKayD5UpperOrbitBoundedCover

/-! Exact bounded support of a fixed original upper series: one even
diagonal singleton or one of the two signed addresses of a positive
gap pair. The right address uses the same finite left representative. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalD5UpperFixed_boundedSupport_iff (z : K) (hord : orderOf z = 6)
    (f : D5McKayUpperRing K) (hr : originalD5UpperRotation K z z⁻¹ f = f)
    (hs : originalD5UpperReflection K f = f) (D : ℕ) (e : Bool →₀ ℕ) :
    (originalD5UpperTotalDegree e ≤ D ∧ MvPowerSeries.coeff (R := K) e f ≠ 0) ↔
    (∃ m ∈ originalD5UpperActiveDiagonal K f D, e = originalD5UpperEvenDiagonalExponent m) ∨
    (∃ p ∈ originalD5UpperActivePair K f D, e = originalD5UpperSixLeftExponent p.1 p.2) ∨
    (∃ p ∈ originalD5UpperActivePair K f D, e = originalD5UpperSixRightExponent p.1 p.2) := by
  constructor
  · rintro ⟨hD, hne⟩
    rcases originalD5UpperFixed_boundedOrbitIndex K z hord f hr hs D e hD hne with h₀ | h₁ | h₂
    · obtain ⟨m, hm, he⟩ := h₀
      refine Or.inl ⟨m, (originalD5UpperActiveDiagonal_mem K f D m).2 ⟨hm, ?_⟩, he⟩
      rw [← he]
      exact hne
    · obtain ⟨p, hp, he⟩ := h₁
      refine Or.inr (Or.inl ⟨p, (originalD5UpperActivePair_mem K f D p).2 ⟨hp, ?_⟩, he⟩)
      rw [← he]
      exact hne
    · obtain ⟨p, hp, he⟩ := h₂
      refine Or.inr (Or.inr ⟨p, (originalD5UpperActivePair_mem K f D p).2 ⟨hp, ?_⟩, he⟩)
      apply (originalD5UpperReflection_rightCoeff_ne_zero_iff K f hs p.1 p.2).1
      rw [← he]
      exact hne
  · rintro (h₀ | h₁ | h₂)
    · obtain ⟨m, hm, rfl⟩ := h₀
      obtain ⟨hmem, hc⟩ := (originalD5UpperActiveDiagonal_mem K f D m).1 hm
      refine ⟨?_, hc⟩
      rw [originalD5UpperEvenDiagonalExponent_totalDegree]
      exact (originalD5UpperDiagonalThrough_mem D m).1 hmem
    · obtain ⟨p, hp, rfl⟩ := h₁
      obtain ⟨hmem, hc⟩ := (originalD5UpperActivePair_mem K f D p).1 hp
      refine ⟨?_, hc⟩
      rw [originalD5UpperSixLeftExponent_totalDegree]
      exact ((originalD5UpperPairThrough_mem D p).1 hmem).2
    · obtain ⟨p, hp, rfl⟩ := h₂
      obtain ⟨hmem, hc⟩ := (originalD5UpperActivePair_mem K f D p).1 hp
      refine ⟨?_, (originalD5UpperReflection_rightCoeff_ne_zero_iff K f hs p.1 p.2).2 hc⟩
      rw [originalD5UpperSixRightExponent_totalDegree]
      exact ((originalD5UpperPairThrough_mem D p).1 hmem).2

#print axioms originalD5UpperFixed_boundedSupport_iff
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
