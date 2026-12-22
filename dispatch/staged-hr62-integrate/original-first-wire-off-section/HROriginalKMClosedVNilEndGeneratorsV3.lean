import HROriginalKMClosedVNilEndTransport

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
open HROriginalKMClosedVSpecialization
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem closedVNilGenerator_zero :
    (originalClosedVNilGenerator K c i hi 0 : ClosedVField K c i hi 0) = 0 :=
  closedVNilEndActual_gen K c i hi 0 (Or.inl rfl)

theorem closedVNilGenerator_four :
    (originalClosedVNilGenerator K c i hi 4 : ClosedVField K c i hi 4) = 0 :=
  closedVNilEndActual_gen K c i hi 4 (Or.inr rfl)

#print axioms closedVNilGenerator_zero
#print axioms closedVNilGenerator_four
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedAdjacentVPair
