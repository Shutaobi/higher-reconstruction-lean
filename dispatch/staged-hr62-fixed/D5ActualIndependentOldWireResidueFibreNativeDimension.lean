import D5ActualIndependentOldWireResidueFibreDimension
import D5ActualFibreBoolPolynomialDimensionTwo

/-! The original old Wire residue fibres have no length-two strict
specialization chain. Supply the literal Bool polynomial bound to
the verified original 7221 geometry at every actual prime. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOpenCoverDimension
open HigherReconstruction.D5Contact.Formal.Geometry.Height
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (x : PrimeSpectrum (HROriginalWireBase.Surface K))

theorem independentOldWireResidueFibre_noTwo_native :
    NoTwoStrictSpecializations (independentOldWireResidueFibre K x) :=
  independentOldWireResidueFibre_noTwo K x
    (actualFibreBoolPolynomial_dimensionTwo (OriginalOldWireResidueField x))

#print axioms independentOldWireResidueFibre_noTwo_native
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
