import HROriginalKMClosedVActualPolynomialRead
import HROriginalKMActualClosedVNilAnnihilator

/-! Same original v as an element of the exact typed whole chart
carrier, to prevent localization inference using two aliases. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalKMClosedAdjacentVPair
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1) (r : Fin 5)

def closedVActualTorusMark : ClosedVField K c i hi r := originalClosedVFibre_v K c i hi r

theorem closedVActualTorusMark_reads :
    closedVActualTorusMark K c i hi r = originalClosedVFibre_v K c i hi r := rfl

#print axioms closedVActualTorusMark_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
