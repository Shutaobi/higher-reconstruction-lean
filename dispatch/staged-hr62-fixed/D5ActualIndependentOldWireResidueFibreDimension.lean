import D5ActualIndependentOldWireResidueFibre
import D5ActualIndependentOldWireFieldDimension

/-! Apply the old strict-specialization theorem to each genuine
residue point of the original Wire, not only the closed origin
or points lifting the later one-parameter arc. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOpenCoverDimension
open HigherReconstruction.D5Contact.Formal.Geometry.Height
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (x : PrimeSpectrum (HROriginalWireBase.Surface K))

theorem independentOldWireResidueFibre_noTwo (dim₂ : ActualPolynomialFibreDimensionTwo (OriginalOldWireResidueField x)) :
    NoTwoStrictSpecializations (independentOldWireResidueFibre K x) := by
  letI : CharZero (OriginalOldWireResidueField x) := originalOldWireResidueField_charZero x
  exact independentOldWireFieldFibre_noTwo K (originalOldWireResidueRead x) dim₂

#print axioms independentOldWireResidueFibre_noTwo
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
