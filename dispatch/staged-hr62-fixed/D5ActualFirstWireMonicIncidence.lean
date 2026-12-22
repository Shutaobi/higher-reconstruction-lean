import D5GeoKMUniversalFirstActualVCutForward
import D5ActualBoolLinearIncidenceElimination
import Mathlib.Tactic.Ring

/-! In the two genuine first-chart ambient rings, prove that the
first incidence equation is literally the monic Bool elimination
equation. The retained variables are the original X̂ and Ŷ, respectively. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K]

def firstUActualMonicOffset : OldUBase K := oldUS K - oldUV K * oldUP K
def firstVActualMonicOffset : OldUBase K := oldUP K - oldUV K * oldUS K

theorem firstUActualMonic_eq :
    firstUProdWireB K = boolLinearIncidenceRel false (oldUV K) (firstUActualMonicOffset K) := by
  unfold firstUProdWireB firstUProdB firstUProdA firstUProdX firstUProdY
    boolLinearIncidenceRel firstUActualMonicOffset
  change MvPolynomial.X true - MvPolynomial.C (oldUS K) -
    MvPolynomial.C (oldUV K) * (MvPolynomial.X false - MvPolynomial.C (oldUP K)) =
    MvPolynomial.X true -
      (MvPolynomial.C (oldUV K) * MvPolynomial.X false +
        MvPolynomial.C (oldUS K - oldUV K * oldUP K))
  simp only [map_sub, map_mul]
  ring

theorem firstVActualMonic_eq :
    firstVProdWireA K = boolLinearIncidenceRel true (oldUV K) (firstVActualMonicOffset K) := by
  unfold firstVProdWireA firstUProdA firstUProdB firstUProdX firstUProdY
    boolLinearIncidenceRel firstVActualMonicOffset
  change MvPolynomial.X false - MvPolynomial.C (oldUP K) -
    MvPolynomial.C (oldUV K) * (MvPolynomial.X true - MvPolynomial.C (oldUS K)) =
    MvPolynomial.X false -
      (MvPolynomial.C (oldUV K) * MvPolynomial.X true +
        MvPolynomial.C (oldUP K - oldUV K * oldUS K))
  simp only [map_sub, map_mul]
  ring

#print axioms firstUActualMonic_eq
#print axioms firstVActualMonic_eq
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
