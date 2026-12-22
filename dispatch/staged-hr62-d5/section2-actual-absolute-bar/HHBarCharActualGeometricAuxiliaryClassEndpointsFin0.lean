import HigherReconstruction.HHBarCharActualGeometricAuxiliaryCycleChainFin0
import HigherReconstruction.HHBarCharActualGeometricAuxiliaryChainQuasisFin0

/-! The two endpoint maps of the auxiliary H-class chain, with the
actual original source and resolved target types named separately. -/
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

abbrev actualGeometricAuxCompletedH_fin0 (h : Nonlinear (embedPotential F)) (m : ℤ) :=
  DiagonalClasses.H (maps (DiagonalComparison.evaluated (embed_split hb))
    (actualGeometricAuxCompleted_fin0 hb h).J) m

abbrev actualGeometricAuxAbsoluteH_fin0 (h : Nonlinear (embedPotential F)) (m : ℤ) :=
  DiagonalClasses.H (maps ((dgAlpha hb).res (DiagonalComparison.evaluated (embed_split hb)))
    (actualGeometricAuxAbsolute_fin0 hb h).J) m

abbrev actualGeometricAuxEnvelopeH_fin0 (h : Nonlinear (embedPotential F)) (m : ℤ) :=
  DiagonalClasses.H (maps (actualAlgebraicGeometricRestrictedProbe ad hb)
    (actualGeometricAuxResolvedProbe_fin0 ad hb h).J) m

abbrev actualGeometricAuxBeforeH_fin0 (h : Nonlinear (embedPotential F)) (m : ℤ) :=
  DiagonalClasses.H (maps (actualAlgebraicGeometricBar ad)
    (actualGeometricAuxResolvedProbe_fin0 ad hb h).J) m

def actualGeometricAuxCompletedClass_fin0 (h : Nonlinear (embedPotential F)) (m : ℤ) :
    DiagonalClasses.H (endComplex (embedPotential F)) m → actualGeometricAuxCompletedH_fin0 hb h m :=
  onH (DiagonalComparison.rho (embed_split hb) (actualGeometricAuxCompleted_fin0 hb h)) m

theorem actualGeometricAuxCompletedClass_surj_fin0 (h : Nonlinear (embedPotential F)) (m : ℤ) :
    Function.Surjective (actualGeometricAuxCompletedClass_fin0 hb h m) :=
  (onH_bij _ (actualGeometricAuxCompleted_quasi_fin0 hb h) m).2

theorem actualGeometricAuxCompletedClass_cls_fin0 (h : Nonlinear (embedPotential F))
    (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    actualGeometricAuxCompletedClass_fin0 hb h m (cls (endComplex (embedPotential F)) m x) =
    cls (maps (DiagonalComparison.evaluated (embed_split hb)) (actualGeometricAuxCompleted_fin0 hb h).J)
      m (actualGeometricAuxCompletedCycle_fin0 hb h m x) := rfl

def actualGeometricAuxBeforeClass_fin0 (h : Nonlinear (embedPotential F)) (m : ℤ) :
    actualGeometricAuxEnvelopeH_fin0 ad hb h m → actualGeometricAuxBeforeH_fin0 ad hb h m :=
  onH (before (actualAlgebraicGeometricSectionSolution_fin0 ad hb).lift
    (actualGeometricAuxResolvedProbe_fin0 ad hb h).J) m

theorem actualGeometricAuxBeforeClass_surj_fin0 (h : Nonlinear (embedPotential F)) (m : ℤ) :
    Function.Surjective (actualGeometricAuxBeforeClass_fin0 ad hb h m) :=
  (onH_bij _ (actualGeometricAuxBeforeSection_quasi_fin0 ad hb h) m).2

#print axioms actualGeometricAuxCompletedClass_surj_fin0
#print axioms actualGeometricAuxCompletedClass_cls_fin0
#print axioms actualGeometricAuxBeforeClass_surj_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
