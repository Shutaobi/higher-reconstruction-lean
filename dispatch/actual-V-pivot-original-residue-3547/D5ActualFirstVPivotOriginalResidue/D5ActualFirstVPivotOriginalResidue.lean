import D5ActualFirstVNormalizationOnOriginalPivots
import D5ActualOriginalResidualCanonicalJacobian

/-! Substitute the same original normalized x′,y′,v into the
already verified five actual relative Jacobians. Consequently
dx′∧dv/x′ and -dy′∧dv/y′ both have coefficient 1 in the local
dp∧dq generator on their literal principal opens. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open UniversalResidual
universe u v
variable (K : Type u) [Field K]
variable (r : Fin 5)

def firstVPivotOriginalWedge (P Q : Polynomial (OldUBase K)) : EAt K r :=
  let p := firstVOriginalNormalizedPivotRead K r P
  let q := firstVOriginalNormalizedPivotRead K r Q
  residualPivotRelativeDP K r p * residualPivotRelativeDQ K r q -
    residualPivotRelativeDQ K r p * residualPivotRelativeDP K r q

theorem firstVPivotOriginalWedge_x :
    firstVPivotOriginalWedge K r (firstVActualXPrimePoly K) (Polynomial.C (oldUV K)) =
      firstVOriginalNormalizedPivotRead K r (firstVActualXPrimePoly K) := by
  simp only [firstVPivotOriginalWedge, firstVOriginalNormalizedPivotRead_xPrime,
    firstVOriginalNormalizedPivotRead_v]
  simpa only [oldToResidual_X, oldToResidual_C] using actualResidualCanonicalJacobian_x K r

theorem firstVPivotOriginalWedge_y :
    firstVPivotOriginalWedge K r (firstVActualYPrimePoly K) (Polynomial.C (oldUV K)) =
      -(firstVOriginalNormalizedPivotRead K r (firstVActualYPrimePoly K)) := by
  simp only [firstVPivotOriginalWedge, firstVOriginalNormalizedPivotRead_yPrime,
    firstVOriginalNormalizedPivotRead_v]
  simpa only [oldToResidual_Y, oldToResidual_C] using actualResidualCanonicalJacobian_y K r

variable {R : Type v} [CommRing R]

theorem firstVPivotOriginalResidue_x (f : EAt K r →+* R) (i : R)
    (h : f (firstVOriginalNormalizedPivotRead K r (firstVActualXPrimePoly K)) * i = 1) :
    f (firstVPivotOriginalWedge K r (firstVActualXPrimePoly K) (Polynomial.C (oldUV K))) * i = 1 := by
  rw [firstVPivotOriginalWedge_x]
  exact h

theorem firstVPivotOriginalResidue_y (f : EAt K r →+* R) (i : R)
    (h : f (firstVOriginalNormalizedPivotRead K r (firstVActualYPrimePoly K)) * i = 1) :
    -f (firstVPivotOriginalWedge K r (firstVActualYPrimePoly K) (Polynomial.C (oldUV K))) * i = 1 := by
  rw [firstVPivotOriginalWedge_y, map_neg, neg_neg]
  exact h

#print axioms firstVPivotOriginalWedge_x
#print axioms firstVPivotOriginalWedge_y
#print axioms firstVPivotOriginalResidue_x
#print axioms firstVPivotOriginalResidue_y
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
