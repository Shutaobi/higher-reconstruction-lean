import HROriginalKMClosedVNilArithmetic
import HROriginalKMClosedVSpecializationRatio

/-! Pure endpoint calculation prior to either actual field tensor:
the nil representative is the very same relation generator. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open HROriginalKMClosedVSpecialization HROriginalKMClosedVPolynomial
universe u
variable (K : Type u) [Field K]

theorem closedVNilEndEquation (r : Fin 5) (h : r=0 ∨ r=4) :
    closedVReducedEquation r (closedVp K) (closedVq K) =
      closedVPrincipalEquation r (closedVp K) (closedVq K) := by
  rcases h with h | h <;> subst r <;> rfl

theorem closedVNilEndAnnOne (r : Fin 5) (h : r=0 ∨ r=4) :
    closedVNilAnn r (closedVp K) (closedVq K) ∣ (1 : ClosedVPivotPoly K) := by
  rcases h with h | h <;> subst r <;> exact one_dvd 1

theorem closedVNilEndGeneric {A : Type u} [CommRing A] (x y : A)
    (h : x*y=0) (hy : y=1) : x=0 := by
  rwa [hy, mul_one] at h

#print axioms closedVNilEndEquation
#print axioms closedVNilEndAnnOne
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
