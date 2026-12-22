import D5ActualCentralMcKayD5UpperOrbitDegree

/-! Exact uniqueness of the coefficient address in each orientation.
The two positive-gap orientations and the even diagonal are disjoint. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation

theorem originalD5UpperEvenDiagonalExponent_injective :
    Function.Injective originalD5UpperEvenDiagonalExponent := by
  intro m l h
  have ht := congrArg (fun e : Bool →₀ ℕ => e true) h
  simp only [originalD5UpperEvenDiagonalExponent, originalD5UpperSixLeftExponent_true] at ht
  omega

theorem originalD5UpperSixLeftAddress_injective :
    Function.Injective (fun p : ℕ × ℕ => originalD5UpperSixLeftExponent p.1 p.2) := by
  intro p q h
  have h₁ := congrArg (fun e : Bool →₀ ℕ => e true) h
  have h₂ := congrArg (fun e : Bool →₀ ℕ => e false) h
  simp only [originalD5UpperSixLeftExponent_true] at h₁
  simp only [originalD5UpperSixLeftExponent_false] at h₂
  exact Prod.ext h₁ (by omega)

theorem originalD5UpperSixRightAddress_injective :
    Function.Injective (fun p : ℕ × ℕ => originalD5UpperSixRightExponent p.1 p.2) := by
  intro p q h
  have h₁ := congrArg (fun e : Bool →₀ ℕ => e false) h
  have h₂ := congrArg (fun e : Bool →₀ ℕ => e true) h
  simp only [originalD5UpperSixRightExponent_false] at h₁
  simp only [originalD5UpperSixRightExponent_true] at h₂
  exact Prod.ext h₁ (by omega)

theorem originalD5UpperOrbitOrientations_distinct (m : ℕ) (p q : ℕ × ℕ)
    (hp : 0 < p.2) (hq : 0 < q.2) :
    originalD5UpperEvenDiagonalExponent m ≠ originalD5UpperSixLeftExponent p.1 p.2 ∧
    originalD5UpperEvenDiagonalExponent m ≠ originalD5UpperSixRightExponent q.1 q.2 ∧
    originalD5UpperSixLeftExponent p.1 p.2 ≠ originalD5UpperSixRightExponent q.1 q.2 := by
  have hd := originalD5UpperEvenDiagonalExponent_axes m
  have hl := originalD5UpperSixLeftExponent_orientation p.1 p.2 hp
  have hr := originalD5UpperSixRightExponent_orientation q.1 q.2 hq
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [← h] at hl
    omega
  · intro h
    rw [← h] at hr
    omega
  · intro h
    rw [h] at hl
    omega

#print axioms originalD5UpperEvenDiagonalExponent_injective
#print axioms originalD5UpperSixLeftAddress_injective
#print axioms originalD5UpperSixRightAddress_injective
#print axioms originalD5UpperOrbitOrientations_distinct
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
