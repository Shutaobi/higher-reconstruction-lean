import D5ActualCentralMcKayD5AmbientInvariantOrbitRecur
import D5ActualCentralMcKayD5UpperOrbitDegree
import D5ActualCentralMcKayD5UpperOrbitBoundedIndices

/-! The actual finite ambient cutoff uses the coefficients of a literal
upper series, indexed by the original even diagonal and left
representatives. This only defines the finite sums in Chart.Ring3. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open scoped BigOperators
universe u
variable (K : Type u) [Field K]
local notation "R" => Chart.Ring3 K

def originalD5AmbientOrbitPairRepresentative (i : K) (n k : ℕ) : R :=
  if n % 2 = 0 then originalD5AmbientOrbitEvenLift K i (n / 2) k
  else originalD5AmbientOrbitOddLift K i (n / 2) k

def originalD5AmbientOrbitDiagonalTerm (s : D5McKayUpperRing K) (m : ℕ) : R :=
  (MvPowerSeries.C (MvPowerSeries.coeff («R» := K)
    (originalD5UpperEvenDiagonalExponent m) s) : R) * originalD5AmbientOrbitU K ^ m

def originalD5AmbientOrbitPairTerm (i : K) (s : D5McKayUpperRing K) (p : ℕ × ℕ) : R :=
  (MvPowerSeries.C (MvPowerSeries.coeff («R» := K)
    (originalD5UpperSixLeftExponent p.1 p.2) s) : R) *
      originalD5AmbientOrbitPairRepresentative K i p.1 p.2

def originalD5AmbientOrbitCutoff (i : K) (s : D5McKayUpperRing K) (D : ℕ) : R :=
  (∑ m ∈ originalD5UpperDiagonalThrough D, originalD5AmbientOrbitDiagonalTerm K s m) +
  ∑ p ∈ originalD5UpperPairThrough D, originalD5AmbientOrbitPairTerm K i s p

#print axioms originalD5AmbientOrbitPairRepresentative
#print axioms originalD5AmbientOrbitDiagonalTerm
#print axioms originalD5AmbientOrbitPairTerm
#print axioms originalD5AmbientOrbitCutoff
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
