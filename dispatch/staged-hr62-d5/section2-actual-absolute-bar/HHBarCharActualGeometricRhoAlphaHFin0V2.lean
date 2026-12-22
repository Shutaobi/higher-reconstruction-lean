import HigherReconstruction.HHBarCharActualGeometricDerivedPostLegsFin0

/-! First original derived restriction, with the map on cohomology typed
before taking congruence. No second restriction occurs in this proof. -/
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

variable (R : Resolution (actualOriginalCompletedProbe_fin0 hb))
  (U : Resolution ((dgAlpha hb).res R.J))

def actualGeomRhoStrictH_fin0 (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    H (maps (actualOriginalCompletedProbe_fin0 hb) (actualOriginalCompletedProbe_fin0 hb)) m :=
  onH (DiagonalComparison.strict (embed_split hb)) m (cls (endComplex (embedPotential F)) m x)

def actualGeomRhoSourceH_fin0 (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    H (maps (actualOriginalCompletedProbe_fin0 hb) R.J) m :=
  onH (DiagonalComparison.rho (embed_split hb) R) m (cls (endComplex (embedPotential F)) m x)

def actualGeomRhoAlphaStrictH_fin0 (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    H (maps (actualOriginalAbsoluteProbe_fin0 hb) (actualOriginalAbsoluteProbe_fin0 hb)) m :=
  let L := actualOriginalCompletedProbe_fin0 hb
  onH ((dgAlpha hb).resMaps L L) m
    (reduceH (constantMap k (Fin n)) (maps L L) m (actualGeomRhoStrictH_fin0 hb m x))

def actualGeomRhoAlphaHMap_fin0 (m : ℤ) :
    H (maps (actualOriginalCompletedProbe_fin0 hb) R.J) m →
      H (maps (actualOriginalAbsoluteProbe_fin0 hb) U.J) m :=
  let L := actualOriginalCompletedProbe_fin0 hb
  fun v => onH ((dgAlpha hb).derived L U) m (reduceH (constantMap k (Fin n)) (maps L R.J) m v)

def actualGeomRhoAlphaUnit_fin0 : Natural (actualOriginalAbsoluteProbe_fin0 hb) U.J :=
  U.unit.comp ((dgAlpha hb).resNat R.unit)

def actualGeomRhoAlphaPostH_fin0 (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    H (maps (actualOriginalAbsoluteProbe_fin0 hb) U.J) m :=
  onH (postLinear (actualOriginalAbsoluteProbe_fin0 hb) (actualGeomRhoAlphaUnit_fin0 hb R U)) m
    (actualGeomRhoAlphaStrictH_fin0 hb m x)

theorem actualGeomRhoAlphaH_read_fin0 (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    actualGeomRhoAlphaHMap_fin0 hb R U m (actualGeomRhoSourceH_fin0 hb R m x) =
      actualGeomRhoAlphaPostH_fin0 hb R U m x := by
  have hR := actualOriginalRho_post_cls_fin0 hb R m x
  have hLift := congrArg (actualGeomRhoAlphaHMap_fin0 hb R U m) hR
  have hRead := actualGeomAbsoluteDerived_post_H_fin0 hb R U m (actualGeomRhoStrictH_fin0 hb m x)
  have h := hLift.trans hRead
  -- Only these endpoints differ from those inferred for the already composed equality.
  dsimp only [actualGeomRhoSourceH_fin0, actualGeomRhoAlphaPostH_fin0,
    actualGeomRhoAlphaUnit_fin0, actualGeomRhoAlphaStrictH_fin0]
  exact h

#print axioms actualGeomRhoAlphaH_read_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
