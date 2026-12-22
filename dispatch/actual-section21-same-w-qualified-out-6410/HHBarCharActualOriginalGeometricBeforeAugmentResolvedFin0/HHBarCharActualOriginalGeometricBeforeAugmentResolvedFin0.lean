import HigherReconstruction.HHBarCharAbsoluteClassSource
import HigherReconstruction.HHBarCharActualNativeAbsoluteClassGeomRoute
import HigherReconstruction.HHBarCharActualGeometricOriginalRhoRestrictPostFin0

/-! Read the existing absolute class of the same strict operator into
the same W as the original bar comparison. Before the true p_geo at
the class level agrees with the postimage of that strict restriction. -/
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

variable {k : Type} {n : ℕ} [Field k] [CharZero k]
  {b : Fin n → P k (Fin n)} {T : Finset (Fin n)} (ad : Adapted T b)
  {F : P k (Fin n)} (hb : Splits F b)

theorem actualOriginalGeometric_beforeAugment_resolved_fin0
    (R : Resolution (asL hb)) (U : Resolution ((dgAlpha hb).res R.J))
    (A : AbsoluteResult hb R U) (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    let W := hochschildResolution hb R U
    let a := algebraicEnvelope ad
    let V := algebraicRestrictedResolution ad hb W
    onH (before (actualAlgebraicGeometricAug ad hb) V.J) m
      (onH (a.derived (diagonalModule hb) V) m
        (reduceH (RingHom.id k) (maps (diagonalModule hb) W.J) m
          (onH (_root_.HigherReconstruction.DiagonalEnriched.out W) m (A.equiv m (cls (endComplex (embedPotential F)) m x))))) =
    onH (postLinear (actualAlgebraicGeometricRestrictedProbe ad hb)
        ((a.resolved W V).unit.comp (actualAlgebraicGeometricAug ad hb))) m
      (cls (maps (actualAlgebraicGeometricRestrictedProbe ad hb)
        (actualAlgebraicGeometricRestrictedProbe ad hb)) m
          (actualAlgebraicGeometricRestrictedStrictCycle ad hb m x)) := by
  let α := dgAlpha hb
  let L := DiagonalComparison.evaluated (embed_split hb)
  let W := hochschildResolution hb R U
  let a := algebraicEnvelope ad
  let V := algebraicRestrictedResolution ad hb W
  let RA := DiagonalOrdinary.resolved hb R
  let J := actualAlgebraicGeometricRestrictedProbe ad hb
  let c := A.equiv m (cls (endComplex (embedPotential F)) m x)
  let i := α.resNat (augment hb)
  let v := onH (_root_.HigherReconstruction.DiagonalEnriched.out W) m c
  have hu :
      (a.resolved (α.resolved RA U) V).unit =
        (a.resolved W V).unit.comp (actualAlgebraicGeometricAug ad hb) := rfl
  calc
    _ = onH (a.derived (α.res L) V) m
          (reduceH (RingHom.id k) (maps (α.res L) W.J) m (onH (before i W.J) m v)) :=
      a.actualDerived_before_onH i V m v
    _ = onH (a.derived (α.res L) V) m
        (reduceH (RingHom.id k) (maps (α.res L) W.J) m
          (onH (α.derived L U) m
            (reduceH (constantMap k (Fin n)) (maps L R.J) m
              (onH (rho (embed_split hb) RA) m (cls (endComplex (embedPotential F)) m x))))) :=
      congrArg (fun z => onH (a.derived (α.res L) V) m
        (reduceH (RingHom.id k) (maps (α.res L) W.J) m z))
        (actualAbsoluteClass_derived_geometric_route hb R U A m (cls (endComplex (embedPotential F)) m x))
    _ = onH (postLinear J (a.resolved (α.resolved RA U) V).unit) m
        (cls (maps J J) m (actualAlgebraicGeometricRestrictedStrictCycle ad hb m x)) :=
      actualGeometricOriginalRho_restrict_post_fin0 ad hb RA U V m x
    _ = _ := by rw [hu]

#print axioms actualOriginalGeometric_beforeAugment_resolved_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
