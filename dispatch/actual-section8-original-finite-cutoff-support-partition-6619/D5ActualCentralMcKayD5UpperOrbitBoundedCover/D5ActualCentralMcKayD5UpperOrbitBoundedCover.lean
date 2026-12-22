import D5ActualCentralMcKayD5UpperOrbitDegree
import D5ActualCentralMcKayD5UpperOrbitBoundedIndices
import D5ActualCentralMcKayD5UpperFixedCoefficientOrbits

/-! Every nonzero coefficient of the same fixed original series at
degree at most D arises at an index in the literal finite cutoffs. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalD5UpperFixed_boundedOrbitIndex (z : K) (hord : orderOf z = 6)
    (f : D5McKayUpperRing K) (hr : originalD5UpperRotation K z z⁻¹ f = f)
    (hs : originalD5UpperReflection K f = f) (D : ℕ) (e : Bool →₀ ℕ)
    (hD : originalD5UpperTotalDegree e ≤ D)
    (hne : MvPowerSeries.coeff (R := K) e f ≠ 0) :
    (∃ m ∈ originalD5UpperDiagonalThrough D, e = originalD5UpperEvenDiagonalExponent m) ∨
    (∃ p ∈ originalD5UpperPairThrough D, e = originalD5UpperSixLeftExponent p.1 p.2) ∨
    (∃ p ∈ originalD5UpperPairThrough D, e = originalD5UpperSixRightExponent p.1 p.2) := by
  rcases originalD5UpperFixed_nonzeroCoeff_orbit K z hord f hr hs e hne with h₀ | h₁ | h₂
  · obtain ⟨m, hm⟩ := h₀.2.1
    have h₂m : e true = 2 * m := by omega
    have he : e = originalD5UpperEvenDiagonalExponent m := h₀.2.2.trans
      (congrArg (fun n : ℕ => originalD5UpperSixLeftExponent n 0) h₂m)
    have hdeg : originalD5UpperTotalDegree e = 4 * m :=
      (congrArg originalD5UpperTotalDegree he).trans
        (originalD5UpperEvenDiagonalExponent_totalDegree m)
    refine Or.inl ⟨m, (originalD5UpperDiagonalThrough_mem D m).2 ?_, he⟩
    rw [← hdeg]
    exact hD
  · obtain ⟨k, ⟨hk, he⟩, _⟩ := h₁.2
    let p : ℕ × ℕ := (e true, k)
    have hdeg : originalD5UpperTotalDegree e = 2 * p.1 + 6 * p.2 :=
      (congrArg originalD5UpperTotalDegree he).trans
        (originalD5UpperSixLeftExponent_totalDegree (e true) k)
    refine Or.inr (Or.inl ⟨p, (originalD5UpperPairThrough_mem D p).2 ⟨hk, ?_⟩, he⟩)
    rw [← hdeg]
    exact hD
  · obtain ⟨k, ⟨hk, he⟩, _⟩ := h₂.2
    let p : ℕ × ℕ := (e false, k)
    have hdeg : originalD5UpperTotalDegree e = 2 * p.1 + 6 * p.2 :=
      (congrArg originalD5UpperTotalDegree he).trans
        (originalD5UpperSixRightExponent_totalDegree (e false) k)
    refine Or.inr (Or.inr ⟨p, (originalD5UpperPairThrough_mem D p).2 ⟨hk, ?_⟩, he⟩)
    rw [← hdeg]
    exact hD

#print axioms originalD5UpperFixed_boundedOrbitIndex
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
