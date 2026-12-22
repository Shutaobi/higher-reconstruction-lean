import D5ActualIndependentOldWireFieldCover
import D5ActualOriginalOldResidualWireFibreQuotient
import D5ActualOriginalOldSixthFieldDimension
import HROriginalKMOpenCoverDimension

/-! The arbitrary true original pre-arc field fibre has no strict
specialization chain of length two. The sole dimension input is
the specified two-variable field polynomial height statement;
no higher direct-image vanishing is asserted here. -/
open AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOpenCoverDimension HROriginalKMSixthPuHPolynomial
open HigherReconstruction.D5Contact.Formal.Geometry.Height
universe u
variable (K : Type u) [Field K] [CharZero K]
variable {F : Type u} [Field F] [CharZero F] (rho : HROriginalWireBase.Surface K →+* F)

theorem independentOldWireFieldChart_noTwo (a : Option (Fin 5))
    (dim₂ : ActualPolynomialFibreDimensionTwo F) :
    NoTwoStrictSpecializations (independentOldWireFieldChart K rho a) := by
  cases a with
  | none =>
    exact noTwoStrictSpecializations_of_affine (R := OriginalOldSixthWireField rho)
      (originalOldSixthField_no_two rho dim₂)
  | some r =>
    exact noTwoStrictSpecializations_of_affine (R := OriginalOldResidualField r rho)
      (originalOldResidualField_no_two r rho dim₂)

theorem independentOldWireFieldFibre_noTwo (dim₂ : ActualPolynomialFibreDimensionTwo F) :
    NoTwoStrictSpecializations (independentOldWireFieldFibre K rho) :=
  noTwoStrictSpecializations_of_openCover (independentOldWireFieldFibreCover K rho)
    (fun a => independentOldWireFieldChart_noTwo K rho a dim₂)

#print axioms independentOldWireFieldChart_noTwo
#print axioms independentOldWireFieldFibre_noTwo
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
