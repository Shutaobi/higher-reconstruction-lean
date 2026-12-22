import HigherReconstruction.DiagonalBRTVFoldSameEquationPartIso31
import HigherReconstruction.DiagonalBRTVLiteralPeriodicReducedMapRead31
import HigherReconstruction.DiagonalBRTVMatrixReal

/-! Both coordinate isomorphisms use one and the same prescribed
realization match of the handed literal factor Q. The original
reduced coherent modules and their π actions are unchanged. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalOrdinary
open PointRecovery PointRecovery.Morita DiagonalRight Axis.MatrixBar.FirstJet
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}

def actualLiteralPeriodicSameRealMatch31 (Q : Z2.Factor (P k I) F) :
    Q.underlying.Match Q.realize := (Z2.realMatch Q).some

variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

def actualLiteralPeriodicEvenRealIso31 :
    (s.actualLiteralEvenFreeCoh31 Q).M ≃ₗ[R] (Fold.Row Q.realize 0 → R) :=
  actualFoldSameEquationReducedIso31 s Q.realize 0 (actualLiteralPeriodicSameRealMatch31 Q).even.symm

def actualLiteralPeriodicOddRealIso31 :
    (s.literalShiftFreeCoh31 Q).M ≃ₗ[R] (Fold.Row Q.realize (-1) → R) :=
  actualFoldSameEquationReducedIso31 s Q.realize (-1) (actualLiteralPeriodicSameRealMatch31 Q).odd.symm

theorem actualLiteralPeriodicEvenRealIso_mk31 (x : Q.size.part (P k I) 0) :
    actualLiteralPeriodicEvenRealIso31 s Q ((LinearMap.range (Factor.actualLiteralEvenScalar31 Q)).mkQ x) =
      foldPartReduce31 s Q.realize 0 ((actualLiteralPeriodicSameRealMatch31 Q).even.symm x) :=
  actualFoldSameEquationReducedIso_mk31 s Q.realize 0 (actualLiteralPeriodicSameRealMatch31 Q).even.symm x

theorem actualLiteralPeriodicOddRealIso_mk31 (x : Q.size.part (P k I) (-1)) :
    actualLiteralPeriodicOddRealIso31 s Q ((LinearMap.range (Factor.literalShiftScalar31 Q)).mkQ x) =
      foldPartReduce31 s Q.realize (-1) ((actualLiteralPeriodicSameRealMatch31 Q).odd.symm x) :=
  actualFoldSameEquationReducedIso_mk31 s Q.realize (-1) (actualLiteralPeriodicSameRealMatch31 Q).odd.symm x

#print axioms actualLiteralPeriodicEvenRealIso31
#print axioms actualLiteralPeriodicOddRealIso31
#print axioms actualLiteralPeriodicEvenRealIso_mk31
#print axioms actualLiteralPeriodicOddRealIso_mk31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
