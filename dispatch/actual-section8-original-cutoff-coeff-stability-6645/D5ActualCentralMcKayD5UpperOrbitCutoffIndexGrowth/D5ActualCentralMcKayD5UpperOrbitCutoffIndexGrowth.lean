import D5ActualCentralMcKayD5UpperOrbitBoundedIndices

/-! Enlarging the original degree cutoff only adds indices of
strictly larger weight. This is independent of all ambient series. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation

theorem originalD5UpperDiagonalThrough_mono {D E : ℕ} (h : D ≤ E) :
    originalD5UpperDiagonalThrough D ⊆ originalD5UpperDiagonalThrough E := by
  intro m hm
  exact (originalD5UpperDiagonalThrough_mem E m).2
    (((originalD5UpperDiagonalThrough_mem D m).1 hm).trans h)

theorem originalD5UpperPairThrough_mono {D E : ℕ} (h : D ≤ E) :
    originalD5UpperPairThrough D ⊆ originalD5UpperPairThrough E := by
  intro p hp
  obtain ⟨hk, hD⟩ := (originalD5UpperPairThrough_mem D p).1 hp
  exact (originalD5UpperPairThrough_mem E p).2 ⟨hk, hD.trans h⟩

theorem originalD5UpperDiagonalThrough_notMem_weight_gt {D m : ℕ}
    (hm : m ∉ originalD5UpperDiagonalThrough D) : D < 4 * m :=
  lt_of_not_ge (fun h => hm ((originalD5UpperDiagonalThrough_mem D m).2 h))

theorem originalD5UpperPairThrough_notMem_weight_gt {D E : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ originalD5UpperPairThrough E) (hD : p ∉ originalD5UpperPairThrough D) :
    D < 2 * p.1 + 6 * p.2 :=
  lt_of_not_ge (fun h => hD ((originalD5UpperPairThrough_mem D p).2
    ⟨((originalD5UpperPairThrough_mem E p).1 hp).1, h⟩))

#print axioms originalD5UpperDiagonalThrough_mono
#print axioms originalD5UpperPairThrough_mono
#print axioms originalD5UpperDiagonalThrough_notMem_weight_gt
#print axioms originalD5UpperPairThrough_notMem_weight_gt
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
