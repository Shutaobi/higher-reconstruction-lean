import D5ActualCentralMcKayD5UpperOrbitFixedPartition
import D5ActualCentralMcKayD5UpperOrbitAddressSeparation

/-! The literal bounded nonzero coefficient set is the disjoint union
of these three finite images. No convergence or range statement. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u
variable (K : Type u) [Field K]

def originalD5UpperDiagonalSupport (f : D5McKayUpperRing K) (D : ℕ) : Finset (Bool →₀ ℕ) := by
  classical
  exact (originalD5UpperActiveDiagonal K f D).image originalD5UpperEvenDiagonalExponent

def originalD5UpperLeftSupport (f : D5McKayUpperRing K) (D : ℕ) : Finset (Bool →₀ ℕ) := by
  classical
  exact (originalD5UpperActivePair K f D).image
    (fun p => originalD5UpperSixLeftExponent p.1 p.2)

def originalD5UpperRightSupport (f : D5McKayUpperRing K) (D : ℕ) : Finset (Bool →₀ ℕ) := by
  classical
  exact (originalD5UpperActivePair K f D).image
    (fun p => originalD5UpperSixRightExponent p.1 p.2)

def originalD5UpperBoundedOrbitSupport (f : D5McKayUpperRing K) (D : ℕ) :
    Finset (Bool →₀ ℕ) := by
  classical
  exact originalD5UpperDiagonalSupport K f D ∪
    (originalD5UpperLeftSupport K f D ∪ originalD5UpperRightSupport K f D)

theorem originalD5UpperFixed_boundedOrbitSupport_mem [CharZero K] (z : K) (hord : orderOf z = 6)
    (f : D5McKayUpperRing K) (hr : originalD5UpperRotation K z z⁻¹ f = f)
    (hs : originalD5UpperReflection K f = f) (D : ℕ) (e : Bool →₀ ℕ) :
    e ∈ originalD5UpperBoundedOrbitSupport K f D ↔
      originalD5UpperTotalDegree e ≤ D ∧ MvPowerSeries.coeff (R := K) e f ≠ 0 := by
  classical
  simp only [originalD5UpperBoundedOrbitSupport, Finset.mem_union,
    originalD5UpperDiagonalSupport, originalD5UpperLeftSupport, originalD5UpperRightSupport,
    Finset.mem_image]
  simpa only [eq_comm] using
    (originalD5UpperFixed_boundedSupport_iff K z hord f hr hs D e).symm

private theorem originalD5UpperActivePair_gap_pos (f : D5McKayUpperRing K) (D : ℕ) (p : ℕ × ℕ)
    (hp : p ∈ originalD5UpperActivePair K f D) : 0 < p.2 :=
  ((originalD5UpperPairThrough_mem D p).1
    ((originalD5UpperActivePair_mem K f D p).1 hp).1).1

theorem originalD5UpperBoundedOrbitSupport_disjoint (f : D5McKayUpperRing K) (D : ℕ) :
    Disjoint (originalD5UpperDiagonalSupport K f D) (originalD5UpperLeftSupport K f D) ∧
    Disjoint (originalD5UpperDiagonalSupport K f D) (originalD5UpperRightSupport K f D) ∧
    Disjoint (originalD5UpperLeftSupport K f D) (originalD5UpperRightSupport K f D) := by
  classical
  simp only [Finset.disjoint_left, originalD5UpperDiagonalSupport, originalD5UpperLeftSupport,
    originalD5UpperRightSupport, Finset.mem_image]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨m, _, hm⟩ ⟨p, hp, he⟩
    have h := originalD5UpperActivePair_gap_pos K f D p hp
    exact (originalD5UpperOrbitOrientations_distinct m p p h h).1 (hm.trans he.symm)
  · rintro _ ⟨m, _, hm⟩ ⟨p, hp, he⟩
    have h := originalD5UpperActivePair_gap_pos K f D p hp
    exact (originalD5UpperOrbitOrientations_distinct m p p h h).2.1 (hm.trans he.symm)
  · rintro _ ⟨p, hp, he⟩ ⟨q, hq, he'⟩
    exact (originalD5UpperOrbitOrientations_distinct 0 p q
      (originalD5UpperActivePair_gap_pos K f D p hp)
      (originalD5UpperActivePair_gap_pos K f D q hq)).2.2 (he.trans he'.symm)

#print axioms originalD5UpperFixed_boundedOrbitSupport_mem
#print axioms originalD5UpperBoundedOrbitSupport_disjoint
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
