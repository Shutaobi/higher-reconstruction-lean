import D5ActualOriginalOldSameUEndDegreeOneFromKarmazyn

/-! Record only degree-one cohomology of the literal original End
complex, using its already defined Coh quotient and the ordinary
same-U exactness. Higher degrees require their own named input. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance : CommRing (chartRing (⊤ : (literalSixChartScheme K).Opens)) :=
  show CommRing ((literalSixChartScheme K).presheaf.obj
    (op (⊤ : (literalSixChartScheme K).Opens)) : Type u) from inferInstance

theorem nativeD5OriginalOldSameUEnd_degreeOneCohomology_of_Karmazyn_Theorem_3_3_1
    (U : (independentOldRawScheme K).Modules)
    (sameOldKarmazynProjective : ∀ S : NativeActualModuleSelfExtension U, S.Splits) :
    Subsingleton (nativeD5OriginalEndSheafTopPositiveCoh K
      ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U) 0) :=
  vanishes (nativeD5OriginalOldSameUEnd_degreeOneExact_of_Karmazyn_Theorem_3_3_1 K U sameOldKarmazynProjective)

#print axioms nativeD5OriginalOldSameUEnd_degreeOneCohomology_of_Karmazyn_Theorem_3_3_1
end HigherReconstruction.D5ActualAffine
end
