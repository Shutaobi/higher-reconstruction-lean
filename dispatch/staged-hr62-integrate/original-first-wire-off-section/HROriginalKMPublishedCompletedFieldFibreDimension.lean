import HROriginalKMOpenCoverDimension
import HROriginalKMPublishedCompletedNamedFibreCover
import D5ActualOriginalResidualFibreDimension
import D5ActualOriginalSixthFibreDimension

/-! The actual original completed field fibre has dimension at most one
in the strict-specialization-chain formulation. The sole standard input
is the dimension bound for a two-variable polynomial ring over the field;
the two actual fibre cuts and their six-chart landing are verified. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular
open HROriginalKMOpenCoverDimension HROriginalKMSixthArcPolynomial
open HigherReconstruction.D5Contact.Formal.Geometry.Height
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {F : Type u} [Field F] (ρ : Local.BaseRing c →+* F)

theorem publishedCompletedNamedFibreChart_noTwo (a : Option (Fin 5))
    (dim₂ : ActualPolynomialFibreDimensionTwo F) :
    NoTwoStrictSpecializations (publishedCompletedNamedFibreChart K c i hi ρ a) := by
  cases a with
  | none =>
    exact noTwoStrictSpecializations_of_affine (R := ActualOriginalSixthFibreRing c i hi ρ)
      (originalSixthFibre_no_two c i hi ρ dim₂)
  | some r =>
    exact noTwoStrictSpecializations_of_affine (R := ActualOriginalResidualFibreRing c i hi r ρ)
      (originalResidualFibre_no_two c i hi r ρ dim₂)

theorem publishedCompletedFieldFibre_noTwo (dim₂ : ActualPolynomialFibreDimensionTwo F) :
    NoTwoStrictSpecializations (publishedCompletedFieldFibre K c i hi ρ) :=
  noTwoStrictSpecializations_of_openCover (publishedCompletedNamedFibreCover K c i hi ρ)
    (fun a => publishedCompletedNamedFibreChart_noTwo K c i hi ρ a dim₂)

#print axioms publishedCompletedNamedFibreChart_noTwo
#print axioms publishedCompletedFieldFibre_noTwo
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
