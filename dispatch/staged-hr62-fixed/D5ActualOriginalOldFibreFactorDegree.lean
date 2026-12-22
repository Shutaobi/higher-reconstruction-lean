import D5ActualOriginalOldFibreFactorCompare
import D5ActualOriginalKMProjectiveOOneDegreeApplication

/-! The degree rule applies to the factor defined by the literal
old graph and its own scalar at the marked vertex. No claim about
determinants or a chosen tilting bundle follows from this alone. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open HROriginalKMMarkedP1 HROriginalPublishedCompletedAmbient
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem actualOldFibre_originalFactor_OOneDegree_from_named_rule
    (degree : (markedP1 K ⟶ markedP1 K) → ℤ)
    (standard : ActualStandardP1OOneDegreeRule K degree) (j a : Option (Fin 4)) :
    degree (actualKMComponentLineToClosed K c i hi a ≫ actualOldFibre_originalClosedFactor K c i hi j) =
      (actualKMExpectedRawFactorDegree j a : ℤ) := by
  rw [actualOldFibre_originalClosedFactor_eq_completedFactor]
  exact actualKMComponentOOneDegree_from_named_Proj_rule K c i hi degree standard j a

#print axioms actualOldFibre_originalFactor_OOneDegree_from_named_rule
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
