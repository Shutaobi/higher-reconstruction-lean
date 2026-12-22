import HigherReconstruction.HHBarCharActualOriginalGeometricBeforeAugmentResolvedFin0
import HigherReconstruction.HHBarCharActualGeometricSectionBeforeClassFin0
import HigherReconstruction.HHBarCharActualNativePostCompositionClass
import HigherReconstruction.HHBarCharActualOriginalBarAbsoluteResolvedReadFin0
import HigherReconstruction.HHBarCharActualGeometricOriginalCycleLiftFin0

/-! The geometric resolved branch on the same native bar, using the
signed Hom-class equality r ~ p_geo s before the common W. -/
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

theorem actualOriginalGeometric_resolved_route_fin0
    (R : Resolution (asL hb)) (U : Resolution ((dgAlpha hb).res R.J))
    (A : AbsoluteResult hb R U) (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    let W := hochschildResolution hb R U
    let a := algebraicEnvelope ad
    let V := algebraicRestrictedResolution ad hb W
    a.actualResolvedClassRoute W V (restrictedAug ad hb) m
      (A.equiv m (cls (endComplex (embedPotential F)) m x)) =
    onH (postLinear (actualAlgebraicGeometricBar ad) (actualOriginalBarResolvedTarget_fin0 ad hb W).unit) m
      (onH (actualAlgebraicGeometricPost ad hb) m
        (cls (actualAlgebraicGeometricHomComplex ad hb) m
          (actualAlgebraicGeometricSectionStrictCycle_fin0 ad hb m x))) := by
  let P := actualAlgebraicGeometricBar ad
  let J := actualAlgebraicGeometricRestrictedProbe ad hb
  let M := actualGeometricSectionOrdinaryTarget ad hb
  let W := hochschildResolution hb R U
  let a := algebraicEnvelope ad
  let V := algebraicRestrictedResolution ad hb W
  let r := restrictedAug ad hb
  let s := (actualAlgebraicGeometricSectionSolution_fin0 ad hb).lift
  let q := actualAlgebraicGeometricAug ad hb
  let η := (actualOriginalBarResolvedTarget_fin0 ad hb W).unit
  let u := cls (maps J J) m (actualAlgebraicGeometricRestrictedStrictCycle ad hb m x)
  let v := onH (a.derived (diagonalModule hb) V) m
    (reduceH (RingHom.id k) (maps (diagonalModule hb) W.J) m
      (onH (_root_.HigherReconstruction.DiagonalEnriched.out W) m (A.equiv m (cls (endComplex (embedPotential F)) m x))))
  have hbefore (w : H (maps M V.J) m) :
      onH (before r V.J) m w = onH (before (q.comp s) V.J) m w := by
    obtain ⟨w,rfl⟩ := (exacts (maps M V.J) m).mkQ_surjective w
    exact actualGeometricSection_before_cls_fin0 ad hb m w
  calc
    _ = onH (before (q.comp s) V.J) m v := hbefore v
    _ = onH (before s V.J) m (onH (before q V.J) m v) :=
      (actualBefore_comp_onH s q m v).symm
    _ = onH (before s V.J) m (onH (postLinear J (η.comp q)) m u) :=
      congrArg (onH (before s V.J) m) (actualOriginalGeometric_beforeAugment_resolved_fin0 ad hb R U A m x)
    _ = onH (postLinear P (η.comp q)) m (onH (before s J) m u) :=
      (actualPost_before_onH s (η.comp q) m u).symm
    _ = onH (postLinear P (η.comp q)) m
        (cls (maps P J) m (actualAlgebraicGeometricSectionStrictCycle_fin0 ad hb m x)) :=
      congrArg (onH (postLinear P (η.comp q)) m)
        (onH_cls (before s J) (actualAlgebraicGeometricRestrictedStrictCycle ad hb m x))
    _ = _ := actualPost_comp_onH q η m
      (cls (maps P J) m (actualAlgebraicGeometricSectionStrictCycle_fin0 ad hb m x))

#print axioms actualOriginalGeometric_resolved_route_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
