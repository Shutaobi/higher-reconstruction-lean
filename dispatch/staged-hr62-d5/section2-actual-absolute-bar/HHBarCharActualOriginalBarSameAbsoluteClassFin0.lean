import HigherReconstruction.HHBarCharActualOriginalGeometricResolvedRouteFin0
import HigherReconstruction.HHBarCharActualGeometricOriginalFixedUnitEvalFin0

/-! Compare the two original classes on the same resolved absolute
diagonal. The comparison is made before evaluation on the test unit. -/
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

def actualOriginalResolvedBarPostH_fin0 (W : Resolution (diagonalModule hb)) (m : ℤ) :
    H (algebraicHomComplex ad hb) m →
      H (maps (algebraicBarSource ad) (actualOriginalBarResolvedTarget_fin0 ad hb W).J) m :=
  fun v => onH (postLinear (algebraicBarSource ad)
    (actualOriginalBarResolvedTarget_fin0 ad hb W).unit) m v

theorem actualOriginalBar_sameAbsoluteClass_of_rep_fin0
    (R : Resolution (asL hb)) (U : Resolution ((dgAlpha hb).res R.J))
    (A : AbsoluteResult hb R U) (p : ℤ) (z : (source ad).bar.cycles p)
    (w : cycles (actualAlgebraicGeometricHomComplex ad hb) (p+1))
    (c : (algebraicHomComplex ad hb).X p)
    (hc : (actualAlgebraicGeometricPost ad hb).app (p+1) w.val +
      (algebraicHomComplex ad hb).d p c = (algebraicCycleMap ad hb p z).val)
    (x : cycles (endComplex (embedPotential F)) (p+1))
    (hx : cls (actualAlgebraicGeometricHomComplex ad hb) (p+1)
      (actualAlgebraicGeometricSectionStrictCycle_fin0 ad hb (p+1) x) =
      cls (actualAlgebraicGeometricHomComplex ad hb) (p+1) w) :
    A.equiv (p+1) (cls (endComplex (embedPotential F)) (p+1) x) =
      algebraicToAbsolute ad hb (hochschildResolution hb R U) p ((source ad).bar.cls p z) := by
  let W := hochschildResolution hb R U
  let V := algebraicRestrictedResolution ad hb W
  let a := algebraicEnvelope ad
  let r := restrictedAug ad hb
  have hi := a.actualResolvedClassRoute_inj W V r
    (envelopeInclusion_quasi (incl ad) (incl_inj ad) (incl_quasi ad)) (restrictedAug_quasi ad hb) (p+1)
  have hx' := congrArg (fun v : H (actualAlgebraicGeometricHomComplex ad hb) (p+1) =>
    onH (actualAlgebraicGeometricPost ad hb) (p+1) v) hx
  have hc' := actualAlgebraicGeometricCycle_post_cls_fin0 ad hb p z w c hc
  have hm := congrArg (actualOriginalResolvedBarPostH_fin0 ad hb W (p+1)) (hx'.trans hc')
  have hg := actualOriginalGeometric_resolved_route_fin0 ad hb R U A (p+1) x
  have hz := actualOriginalBar_toAbsolute_resolved_route_fin0 ad hb W p z
  have h := (hg.trans hm).trans hz.symm
  exact hi h

#print axioms actualOriginalBar_sameAbsoluteClass_of_rep_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
