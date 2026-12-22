import D5ActualKMSpinPlusWallOriginalUSixthOpen
import D5ActualKMSpinPlusWallV2Affine

/-! The original first projective ratio reads the standard variable
on both actual spin-plus source halves over the whole wall. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K]

theorem actualKMSpinPlusWallOriginalVHalfFirstRatio :
    actualKMSpinPlusWallPivotRead K (eAtCoeff K 2 (MvPolynomial.X (none : Option (Fin 5)))) =
      Polynomial.X :=
  (actualKMSpinPlusWallPivotRead_coeff K (MvPolynomial.X (none : Option (Fin 5)))).trans
    (actualKMSpinPlusWallCoeff_X K none)

variable [CharZero K]

theorem actualKMSpinPlusWallOriginalUHalfFirstRatio :
    actualKMSpinPlusWallOriginalUSixthRead K (oldUBaseToPu K (oldUV K)) =
      algebraMap (Polynomial (ActualKMSpinPlusWallBase K)) (ActualKMSpinPlusWallUSixthOpen K) Polynomial.X :=
  (actualKMSpinPlusWallOriginalUSixthRead_base K (oldUV K)).trans
    (congrArg (algebraMap (Polynomial (ActualKMSpinPlusWallBase K)) (ActualKMSpinPlusWallUSixthOpen K))
      (actualKMSpinPlusWallUSixthBaseRead_u K))

#print axioms actualKMSpinPlusWallOriginalVHalfFirstRatio
#print axioms actualKMSpinPlusWallOriginalUHalfFirstRatio
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
