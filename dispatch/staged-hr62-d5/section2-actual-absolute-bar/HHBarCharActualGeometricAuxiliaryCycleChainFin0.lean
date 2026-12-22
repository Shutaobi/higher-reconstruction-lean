import HigherReconstruction.HHBarCharActualGeometricAuxiliaryResolutionsFin0

/-! Follow the supplied geometric endomorphism through the two exact
derived restrictions of the original probe. The cochains are the ones
given by rho and the two native derived chains, not chosen H-classes. -/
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

def actualGeometricAuxCompletedCycle_fin0 (h : Nonlinear (embedPotential F))
    (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    cycles (maps (DiagonalComparison.evaluated (embed_split hb))
      (actualGeometricAuxCompleted_fin0 hb h).J) m :=
  onCycles (DiagonalComparison.rho (embed_split hb)
    (actualGeometricAuxCompleted_fin0 hb h)) m x

def actualGeometricAuxAbsoluteCycle_fin0 (h : Nonlinear (embedPotential F))
    (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    cycles (maps ((dgAlpha hb).res (DiagonalComparison.evaluated (embed_split hb)))
      (actualGeometricAuxAbsolute_fin0 hb h).J) m :=
  onCycles ((dgAlpha hb).derived (DiagonalComparison.evaluated (embed_split hb))
    (actualGeometricAuxAbsolute_fin0 hb h)) m
    (DiagonalDGA.reduceCycle (constantMap k (Fin n))
      (actualGeometricAuxCompletedCycle_fin0 hb h m x))

def actualGeometricAuxEnvelopeCycle_fin0 (h : Nonlinear (embedPotential F))
    (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    cycles (maps (actualAlgebraicGeometricRestrictedProbe ad hb)
      (actualGeometricAuxResolvedProbe_fin0 ad hb h).J) m :=
  onCycles ((envelopeInclusion (incl ad) (incl_inj ad)).derived
    ((dgAlpha hb).res (DiagonalComparison.evaluated (embed_split hb)))
    (actualGeometricAuxEnvelope_fin0 ad hb h)) m
    (DiagonalDGA.reduceCycle (RingHom.id k) (actualGeometricAuxAbsoluteCycle_fin0 hb h m x))

#print axioms actualGeometricAuxEnvelopeCycle_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
