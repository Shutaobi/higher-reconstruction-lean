import HROriginalKMOriginalArcSixthPolynomial
import D5ActualOriginalSixthOffPointWireRead

/-! The actual original contraction's wire Ẑ is the free Bool.true
coordinate in the verified sixth V,Ẑ Pu·H polynomial open. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthArcPolynomial
open GenericDoubleRoot Weyl Singular
open HROriginalResidualOffWireReads HROriginalSecondChartOriginalSurface
open HROriginalKMSixthPuHPolynomial HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.NamedPrincipalBaseChange
universe u
variable (K : Type u) [Field K]

local instance actualOldUZCartan : Algebra (OriginalSixthBase K) (OldUBase K) :=
  (oldUSixthBScalar K).toAlgebra

theorem originalOldSixthZ_polynomial :
    oldUBase_polynomial_over_originalB K (oldUZ K) = MvPolynomial.X true := by
  change MvPolynomial.sumToIter K Bool (Fin 5)
    (MvPolynomial.rename (_ : OldUParam → Bool ⊕ Fin 5) (MvPolynomial.X OldUParam.z)) = _
  rw [MvPolynomial.rename_X]
  change MvPolynomial.sumToIter K Bool (Fin 5) (MvPolynomial.X (Sum.inl true)) = _
  exact MvPolynomial.sumToIter_Xl K Bool (Fin 5) true

variable [CharZero K] (c : K)

theorem originalArcSixthPolynomial_reads_wireZ :
    originalArcSixthPolynomialEquiv K c
      (chartToFirstArcTensor c (originalSixthSurfaceScalar K)
        (originalSixthSurfaceScalar K (originalWireZMark K))) =
    algebraMap (OriginalSixthArcPolynomial K) (OriginalSixthArcPolynomialOpen K c)
      (MvPolynomial.X true) := by
  rw [originalSixthSurfaceScalar_Z, originalArcSixthPolynomialEquiv_old]
  change originalSixthArcOldRead K c
    (oldSixthPuHLocalizationEquiv K (oldUPuEliminationEquiv K (oldUBaseToPu K (oldUZ K)))) = _
  rw [oldUPuElimination_read, oldSixthPuHLocalizationEquiv_read, originalOldSixthZ_polynomial]
  have he := localizeAlong_read (originalSixthArcSpecialize K c) (oldSixthPuHDenominator K)
    (MvPolynomial.X true : OriginalSixthPolynomial K)
  have hs : originalSixthArcSpecialize K c (MvPolynomial.X true) = MvPolynomial.X true :=
    MvPolynomial.map_X (parameter c) true
  exact he.trans (congrArg (algebraMap (OriginalSixthArcPolynomial K)
    (OriginalSixthArcPolynomialOpen K c)) hs)

#print axioms originalOldSixthZ_polynomial
#print axioms originalArcSixthPolynomial_reads_wireZ
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthArcPolynomial
end
