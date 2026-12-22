import HigherReconstruction.HHBarCharActualGeometricSectionStrictCycleFin0
import HigherReconstruction.HHBarCharActualNativeTestArgumentClass

/-! For a supplied strict geometric endomorphism, evaluating after
precomposition with the actual bar section gives its same evaluation
class at any exact old geometric unit representative. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open DiagonalEnriched DiagonalOrdinary.Biaction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open DiagonalRegularCoefficients FormalCoordinateErasure FormalSeriesPartial
open BarTriangular BarCoderivation BarDesuspension HHBarMap

universe u v

private theorem test_before_cycle_cls {Λ : Type u} [CommRing Λ]
    {Q : DiagonalRight.Source.{u,v,0} Λ} {P M N : ModuleR Q} {X : Q.Obj} {m : ℤ}
    (s : Natural P M) (e : cycles (P.c X) 0) (z : cycles (maps M N) m) :
    onH (DiagonalAction.test N (M := P) (X := X) e) m
      (cls (maps P N) m (onCycles (before s N) m z)) =
    onH (DiagonalAction.test N (M := M) (X := X) (onCycles (s.atObj X) 0 e)) m
      (cls (maps M N) m z) := rfl

variable {k : Type} {n : ℕ} [Field k] [CharZero k]
  {b : Fin n → P k (Fin n)} {T : Finset (Fin n)} (ad : Adapted T b)
  {F : P k (Fin n)} (hb : Splits F b)

abbrev actualAlgebraicGeometricSectionStrictEval_fin0 (m : ℤ)
    (x : cycles (endComplex (embedPotential F)) m) :=
  let J := actualAlgebraicGeometricRestrictedProbe ad hb
  let P := actualAlgebraicGeometricBar ad
  onH (DiagonalAction.test J (M := P) (X := ()) (testUnit ad)) m
    (cls (maps P J) m (actualAlgebraicGeometricSectionStrictCycle_fin0 ad hb m x))

abbrev actualAlgebraicGeometricRestrictedStrictEval_fin0 (m : ℤ)
    (x : cycles (endComplex (embedPotential F)) m)
    (y : cycles (actualAlgebraicGeometricFixedComplex ad hb) 0) :=
  let J := actualAlgebraicGeometricRestrictedProbe ad hb
  onH (DiagonalAction.test J (M := J) (X := ()) y) m
    (cls (maps J J) m (actualAlgebraicGeometricRestrictedStrictCycle ad hb m x))

theorem actualAlgebraicGeometricSectionStrict_unitClass_fin0 (m : ℤ)
    (x : cycles (endComplex (embedPotential F)) m)
    (y : cycles (actualAlgebraicGeometricFixedComplex ad hb) 0)
    (hy : ((actualAlgebraicGeometricAug ad hb).atObj ()).app 0 y.val =
      ((restrictedAug ad hb).atObj ()).app 0 (testUnit ad).val) :
    actualAlgebraicGeometricSectionStrictEval_fin0 ad hb m x =
      actualAlgebraicGeometricRestrictedStrictEval_fin0 ad hb m x y := by
  let J := actualAlgebraicGeometricRestrictedProbe ad hb
  let w := actualAlgebraicGeometricRestrictedStrictCycle ad hb m x
  calc
    _ = actualAlgebraicGeometricRestrictedStrictEval_fin0 ad hb m x
        (actualAlgebraicGeometricSectionTestUnit_fin0 ad hb) :=
      test_before_cycle_cls (N := J) (X := ())
        (actualAlgebraicGeometricSectionSolution_fin0 ad hb).lift (testUnit ad) w
    _ = _ := DiagonalAction.test_eq_of_argument_cls (M := J) (N := J) (X := ()) m
      (actualAlgebraicGeometricSectionTestUnit_fin0 ad hb) y
      (actualAlgebraicGeometricSectionTestUnit_cls_fin0 ad hb y hy)
      (cls (maps J J) m w)

#print axioms actualAlgebraicGeometricSectionStrict_unitClass_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
