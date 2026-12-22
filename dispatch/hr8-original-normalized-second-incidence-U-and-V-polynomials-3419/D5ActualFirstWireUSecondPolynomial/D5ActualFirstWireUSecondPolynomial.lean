import D5ActualFirstWireMonicIncidence
import Mathlib.Tactic.Ring

/-! The second genuine first-u incidence equation after eliminating Ŷ.
The source and equation are still polynomials, not a zero class in the
old chart quotient. Its coefficient of the retained coordinate is the
same H=1+V²Z inverted on the entire actual sixth chart. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K]

theorem firstUActual_second_eliminated_equation :
    boolLinearIncidenceEval false (oldUV K) (firstUActualMonicOffset K) (firstUProdWireC K) =
      (Polynomial.X - Polynomial.C (oldUP K)) * Polynomial.C (oldUH K) +
        Polynomial.C (2 * (oldUP K + oldUV K * oldUQ K)) := by
  let f := boolLinearIncidenceEval false (oldUV K) (firstUActualMonicOffset K)
  have hY : f (MvPolynomial.X true) =
      Polynomial.C (oldUV K) * Polynomial.X + Polynomial.C (firstUActualMonicOffset K) :=
    boolLinearIncidenceEval_dep false (oldUV K) (firstUActualMonicOffset K)
  have hX : f (MvPolynomial.X false) = Polynomial.X :=
    boolLinearIncidenceEval_free false (oldUV K) (firstUActualMonicOffset K)
  have hC (z : OldUBase K) : f (MvPolynomial.C z) = Polynomial.C z :=
    boolLinearIncidenceEval_C false (oldUV K) (firstUActualMonicOffset K) z
  change f (firstUProdWireC K) = _
  simp only [firstUProdWireC, firstUProdC, firstUProdD, firstUProdX, firstUProdY,
    map_add, map_mul, hX, hY, hC]
  rw [oldUH, firstUActualMonicOffset, oldUQ_original]
  simp only [map_add, map_mul, map_pow, map_sub, map_one, map_ofNat]
  ring

#print axioms firstUActual_second_eliminated_equation
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
