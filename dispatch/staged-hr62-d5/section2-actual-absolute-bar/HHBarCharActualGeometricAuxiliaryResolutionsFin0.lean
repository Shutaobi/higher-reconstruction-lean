import HigherReconstruction.HHBarCharActualGeometricRestrictedStrictCycle
import HigherReconstruction.DiagonalKunnethAbsolute
import HigherReconstruction.DiagonalFieldResolution

/-! The three actual auxiliary resolution legs used only to certify
classes of maps into the original geometric module. The original
geometric augmentation and its target have not been replaced. -/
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

def actualGeometricAuxCompleted_fin0 (h : Nonlinear (embedPotential F)) :
    Resolution (DiagonalComparison.evaluated (embed_split hb)) :=
  (dgAlpha hb).coResolution (absoluteEnvelope_quasi hb h)
    (DiagonalComparison.evaluated (embed_split hb))

def actualGeometricAuxAbsolute_fin0 (h : Nonlinear (embedPotential F)) :
    Resolution ((dgAlpha hb).res (actualGeometricAuxCompleted_fin0 hb h).J) :=
  fieldResolution (absoluteAlgebra b)
    ((dgAlpha hb).res (actualGeometricAuxCompleted_fin0 hb h).J)

def actualGeometricAuxEnvelope_fin0 (h : Nonlinear (embedPotential F)) :
    Resolution ((envelopeInclusion (incl ad) (incl_inj ad)).res
      (actualGeometricAuxAbsolute_fin0 hb h).J) :=
  fieldResolution (enveloped (incl ad) (incl_inj ad))
    ((envelopeInclusion (incl ad) (incl_inj ad)).res (actualGeometricAuxAbsolute_fin0 hb h).J)

def actualGeometricAuxResolvedProbe_fin0 (h : Nonlinear (embedPotential F)) :
    Resolution (actualAlgebraicGeometricRestrictedProbe ad hb) :=
  (envelopeInclusion (incl ad) (incl_inj ad)).resolved
    ((dgAlpha hb).resolved (actualGeometricAuxCompleted_fin0 hb h)
      (actualGeometricAuxAbsolute_fin0 hb h))
    (actualGeometricAuxEnvelope_fin0 ad hb h)

theorem actualGeometricAuxResolvedProbe_unit_read_fin0 (h : Nonlinear (embedPotential F))
    (q : ℤ) (z : ((actualAlgebraicGeometricRestrictedProbe ad hb).c ()).X q) :
    ((actualGeometricAuxResolvedProbe_fin0 ad hb h).unit.atObj ()).app q z =
      ((actualGeometricAuxEnvelope_fin0 ad hb h).unit.atObj ()).app q
        (((actualGeometricAuxAbsolute_fin0 hb h).unit.atObj ()).app q
          (((actualGeometricAuxCompleted_fin0 hb h).unit.atObj ()).app q z)) := rfl

#print axioms actualGeometricAuxResolvedProbe_unit_read_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
