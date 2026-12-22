import D5ActualFirstWireVSecondPolynomial
import D5GeoKMUniversalResidualOldMap
import Mathlib.Tactic.Ring

/-! Read the relative normalized variables in the actual old V
chart and on each of the five original residual charts. The
normalization counted by the jet determinant is precisely the
one in the original chart maps, not an unrelated reparameterization. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K]

def firstVOriginalNormalizedRead : Polynomial (OldUBase K) →+* OldVChart K :=
  Polynomial.eval₂RingHom (firstVBaseToOldV K)
    (originalOldVB K + firstVBaseToOldV K (oldUS K))

theorem firstVOriginalNormalizedRead_C (a : OldUBase K) :
    firstVOriginalNormalizedRead K (Polynomial.C a) = firstVBaseToOldV K a :=
  Polynomial.eval₂_C _ _
private theorem firstVOriginalNormalizedRead_X :
    firstVOriginalNormalizedRead K Polynomial.X = originalOldVB K + firstVBaseToOldV K (oldUS K) :=
  Polynomial.eval₂_X _ _

theorem firstVOriginalNormalizedRead_xPrime :
    firstVOriginalNormalizedRead K (firstVActualXPrimePoly K) = oldVX K := by
  rw [firstVActualXPrimePoly, map_add, map_sub, firstVOriginalNormalizedRead_X,
    firstVOriginalNormalizedRead_C, firstVOriginalNormalizedRead_C, map_mul, map_ofNat,
    firstVBase_read_G, originalOldVB]
  ring

theorem firstVOriginalNormalizedRead_yPrime :
    firstVOriginalNormalizedRead K (firstVActualYPrimePoly K) = oldVY K :=
  (firstVOriginalNormalizedRead_C K _).trans (firstVBase_read_Y K)

theorem firstVOriginalNormalizedRead_ratio :
    firstVOriginalNormalizedRead K (Polynomial.C (oldUV K)) = originalOldVU K :=
  (firstVOriginalNormalizedRead_C K _).trans (firstVBase_read_U K)

def firstVOriginalNormalizedPivotRead (r : Fin 5) :
    Polynomial (OldUBase K) →+* EAt K r :=
  (oldToResidual K r).comp (firstVOriginalNormalizedRead K)

theorem firstVOriginalNormalizedPivotRead_xPrime (r : Fin 5) :
    firstVOriginalNormalizedPivotRead K r (firstVActualXPrimePoly K) = oldXAt K r := by
  change oldToResidual K r (firstVOriginalNormalizedRead K (firstVActualXPrimePoly K)) = _
  rw [firstVOriginalNormalizedRead_xPrime, oldToResidual_X]

theorem firstVOriginalNormalizedPivotRead_yPrime (r : Fin 5) :
    firstVOriginalNormalizedPivotRead K r (firstVActualYPrimePoly K) = oldYAt K r := by
  change oldToResidual K r (firstVOriginalNormalizedRead K (firstVActualYPrimePoly K)) = _
  rw [firstVOriginalNormalizedRead_yPrime, oldToResidual_Y]

theorem firstVOriginalNormalizedPivotRead_v (r : Fin 5) :
    firstVOriginalNormalizedPivotRead K r (Polynomial.C (oldUV K)) =
      eAtCoeff K r (MvPolynomial.X none) := by
  change oldToResidual K r (firstVOriginalNormalizedRead K (Polynomial.C (oldUV K))) = _
  rw [firstVOriginalNormalizedRead_ratio, originalOldVU, oldToResidual_C]

theorem firstVOriginalNormalizedPivotRead_root (r j : Fin 5) :
    firstVOriginalNormalizedPivotRead K r (Polynomial.C (oldURoot K j)) =
      eAtCoeff K r (MvPolynomial.X (some j)) := by
  change oldToResidual K r (firstVOriginalNormalizedRead K (Polynomial.C (oldURoot K j))) = _
  rw [firstVOriginalNormalizedRead_C, firstVBase_read_root, oldToResidual_C]

#print axioms firstVOriginalNormalizedRead_xPrime
#print axioms firstVOriginalNormalizedRead_yPrime
#print axioms firstVOriginalNormalizedRead_ratio
#print axioms firstVOriginalNormalizedPivotRead_xPrime
#print axioms firstVOriginalNormalizedPivotRead_yPrime
#print axioms firstVOriginalNormalizedPivotRead_v
#print axioms firstVOriginalNormalizedPivotRead_root
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
