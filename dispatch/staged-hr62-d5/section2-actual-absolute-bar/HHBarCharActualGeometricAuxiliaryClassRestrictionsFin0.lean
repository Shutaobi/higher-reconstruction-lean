import HigherReconstruction.HHBarCharActualGeometricAuxiliaryClassEndpointsFin0
import HigherReconstruction.HHBarCharActualAuxiliaryReducedClassTransport

/-! Two individually typed native restriction maps on H. Each reads
the actual closed cycle at that stage, before any composite coverage. -/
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

def actualGeometricAuxAbsoluteClass_fin0 (h : Nonlinear (embedPotential F)) (m : ℤ) :
    actualGeometricAuxCompletedH_fin0 hb h m → actualGeometricAuxAbsoluteH_fin0 hb h m :=
  reducedClassTransport (constantMap k (Fin n))
    ((dgAlpha hb).derived (DiagonalComparison.evaluated (embed_split hb))
      (actualGeometricAuxAbsolute_fin0 hb h)) m

theorem actualGeometricAuxAbsoluteClass_surj_fin0 (h : Nonlinear (embedPotential F)) (m : ℤ) :
    Function.Surjective (actualGeometricAuxAbsoluteClass_fin0 hb h m) :=
  reducedClassTransport_surjective (constantMap k (Fin n))
    ((dgAlpha hb).derived (DiagonalComparison.evaluated (embed_split hb))
      (actualGeometricAuxAbsolute_fin0 hb h)) m (actualGeometricAuxAbsolute_quasi_fin0 hb h)

theorem actualGeometricAuxAbsoluteClass_cls_fin0 (h : Nonlinear (embedPotential F))
    (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    actualGeometricAuxAbsoluteClass_fin0 hb h m
      (cls (maps (DiagonalComparison.evaluated (embed_split hb))
        (actualGeometricAuxCompleted_fin0 hb h).J) m (actualGeometricAuxCompletedCycle_fin0 hb h m x)) =
    cls (maps ((dgAlpha hb).res (DiagonalComparison.evaluated (embed_split hb)))
      (actualGeometricAuxAbsolute_fin0 hb h).J) m (actualGeometricAuxAbsoluteCycle_fin0 hb h m x) :=
  reducedClassTransport_cls (constantMap k (Fin n))
    ((dgAlpha hb).derived (DiagonalComparison.evaluated (embed_split hb))
      (actualGeometricAuxAbsolute_fin0 hb h)) m (actualGeometricAuxCompletedCycle_fin0 hb h m x)

def actualGeometricAuxEnvelopeClass_fin0 (h : Nonlinear (embedPotential F)) (m : ℤ) :
    actualGeometricAuxAbsoluteH_fin0 hb h m → actualGeometricAuxEnvelopeH_fin0 ad hb h m :=
  reducedClassTransport (RingHom.id k)
    ((envelopeInclusion (incl ad) (incl_inj ad)).derived
      ((dgAlpha hb).res (DiagonalComparison.evaluated (embed_split hb)))
      (actualGeometricAuxEnvelope_fin0 ad hb h)) m

theorem actualGeometricAuxEnvelopeClass_surj_fin0 (h : Nonlinear (embedPotential F)) (m : ℤ) :
    Function.Surjective (actualGeometricAuxEnvelopeClass_fin0 ad hb h m) :=
  reducedClassTransport_surjective (RingHom.id k)
    ((envelopeInclusion (incl ad) (incl_inj ad)).derived
      ((dgAlpha hb).res (DiagonalComparison.evaluated (embed_split hb)))
      (actualGeometricAuxEnvelope_fin0 ad hb h)) m (actualGeometricAuxEnvelope_quasi_fin0 ad hb h)

theorem actualGeometricAuxEnvelopeClass_cls_fin0 (h : Nonlinear (embedPotential F))
    (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    actualGeometricAuxEnvelopeClass_fin0 ad hb h m
      (cls (maps ((dgAlpha hb).res (DiagonalComparison.evaluated (embed_split hb)))
        (actualGeometricAuxAbsolute_fin0 hb h).J) m (actualGeometricAuxAbsoluteCycle_fin0 hb h m x)) =
    cls (maps (actualAlgebraicGeometricRestrictedProbe ad hb)
      (actualGeometricAuxResolvedProbe_fin0 ad hb h).J) m
        (actualGeometricAuxEnvelopeCycle_fin0 ad hb h m x) :=
  reducedClassTransport_cls (RingHom.id k)
    ((envelopeInclusion (incl ad) (incl_inj ad)).derived
      ((dgAlpha hb).res (DiagonalComparison.evaluated (embed_split hb)))
      (actualGeometricAuxEnvelope_fin0 ad hb h)) m (actualGeometricAuxAbsoluteCycle_fin0 hb h m x)

#print axioms actualGeometricAuxAbsoluteClass_surj_fin0
#print axioms actualGeometricAuxAbsoluteClass_cls_fin0
#print axioms actualGeometricAuxEnvelopeClass_surj_fin0
#print axioms actualGeometricAuxEnvelopeClass_cls_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
