import HigherReconstruction.DiagonalBRTVActualKoszulCohsConstructedLiteralDrinfeld31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstChosenLiteralDrinfeld34_31

/-! The two actual literal native quotients are constructed on successive
exact sources. A single cited Drinfeld theorem schema supplies both
ordinary localization laws, with no seed or separate h₁ input. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)

def actualKoszulCohsConstructedFirstLiteral31 (F : P k I) : ActualKoszulCohsFirstDrinfeldLiftModel31 F :=
  actualKoszulCohsFirstChosenLiteral31 (actualKoszulCohsConstructedFirstSeed31 F)

omit [Fintype I] in
theorem actualKoszulCohsConstructedFirstLiteral_isLocalization31 (F : P k I)
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k) :
    (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 (actualKoszulCohsConstructedFirstLiteral31 F)).IsLocalization
      (actualKoszulCohsHZeroQuasi31 F) :=
  actualKoszulCohsFirstChosenLiteral_isLocalization_of_Drinfeld34_31
    (actualKoszulCohsConstructedFirstSeed31 F) hNamed

def actualKoszulCohsConstructedDoubleLiteral31 :
    ActualKoszulCohsSecondDrinfeldLiftModel31 s (actualKoszulCohsConstructedFirstLiteral31 F) :=
  actualKoszulCohsConstructedSecondLiteral31 s (actualKoszulCohsConstructedFirstLiteral31 F)

theorem actualKoszulCohsConstructedDoubleLiteral_isLocalization31 (a : Affine F)
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hMap : NativeBoundedProjectiveQAcHomOnto31 R) :
    (actualKoszulCohsSecondDrinfeldHZeroIngress31 s (actualKoszulCohsConstructedFirstLiteral31 F)
      (actualKoszulCohsConstructedDoubleLiteral31 s)).IsLocalization
      (actualKoszulCohsSecondDrinfeldNativeW31 s (actualKoszulCohsConstructedFirstLiteral31 F) a
        (actualKoszulCohsConstructedFirstLiteral_isLocalization31 F hNamed)) :=
  actualKoszulCohsConstructedSecondLiteral_isLocalization31 s (actualKoszulCohsConstructedFirstLiteral31 F)
    a (actualKoszulCohsConstructedFirstLiteral_isLocalization31 F hNamed) hNamed hMap

#print axioms actualKoszulCohsConstructedFirstLiteral31
#print axioms actualKoszulCohsConstructedFirstLiteral_isLocalization31
#print axioms actualKoszulCohsConstructedDoubleLiteral31
#print axioms actualKoszulCohsConstructedDoubleLiteral_isLocalization31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
