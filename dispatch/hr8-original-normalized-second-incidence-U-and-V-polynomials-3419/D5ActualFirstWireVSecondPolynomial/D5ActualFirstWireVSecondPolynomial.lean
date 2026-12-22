import D5ActualFirstWireMonicIncidence
import Mathlib.Tactic.Ring

/-! The second genuine first-v incidence equation literally becomes
X′Y′+2∏(U+b_j) after eliminating the original X̂. We do not
conclude this by setting both classes zero in their common quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K]

def firstVActualXPrimePoly : Polynomial (OldUBase K) :=
  Polynomial.X - Polynomial.C (oldUS K) + Polynomial.C (2 * firstVParamG K)
def firstVActualYPrimePoly : Polynomial (OldUBase K) :=
  Polynomial.C (oldUZ K + oldUV K ^ 2)

theorem firstVActual_second_eliminated_equation :
    boolLinearIncidenceEval true (oldUV K) (firstVActualMonicOffset K) (firstVProdWireD K) =
      firstVActualXPrimePoly K * firstVActualYPrimePoly K +
        Polynomial.C (2 * firstVParamProduct K) := by
  let f := boolLinearIncidenceEval true (oldUV K) (firstVActualMonicOffset K)
  have hX : f (MvPolynomial.X false) =
      Polynomial.C (oldUV K) * Polynomial.X + Polynomial.C (firstVActualMonicOffset K) :=
    boolLinearIncidenceEval_dep true (oldUV K) (firstVActualMonicOffset K)
  have hY : f (MvPolynomial.X true) = Polynomial.X :=
    boolLinearIncidenceEval_free true (oldUV K) (firstVActualMonicOffset K)
  have hC (z : OldUBase K) : f (MvPolynomial.C z) = Polynomial.C z :=
    boolLinearIncidenceEval_C true (oldUV K) (firstVActualMonicOffset K) z
  change f (firstVProdWireD K) = _
  simp only [firstVProdWireD, firstUProdC, firstUProdD, firstUProdX, firstUProdY,
    map_add, map_mul, hX, hY, hC]
  rw [firstVActualXPrimePoly, firstVActualYPrimePoly, firstVActualMonicOffset,
    firstVParamProduct_monic, oldUQ_original]
  simp only [map_add, map_mul, map_pow, map_sub, map_ofNat]
  ring

#print axioms firstVActual_second_eliminated_equation
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
