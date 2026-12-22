import HigherReconstruction.HHBarCharActualGeometricAuxiliaryResolutionsFin0
import HigherReconstruction.HHBarCharActualGeometricSectionQuasiFin0
import HigherReconstruction.DiagonalThickYoneda
import HigherReconstruction.DiagonalRHomHocolim
import HigherReconstruction.DiagonalRHomRestriction

/-! Quasi-isomorphisms of the actual auxiliary legs. No abstract
comparison or extra external condition is inserted: the formal
Yoneda, telescope and coefficient-restriction theorems are applied
to the stated original modules and the exact originally chosen section. -/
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

theorem actualGeometricAuxCompleted_quasi_fin0 (h : Nonlinear (embedPotential F)) :
    Quasi (DiagonalComparison.rho (embed_split hb) (actualGeometricAuxCompleted_fin0 hb h)) :=
  DiagonalComparison.rho_quasi (embed_split hb) (actualGeometricAuxCompleted_fin0 hb h) h
    (DiagonalEnriched.thickYoneda (DiagonalComparison.point (embed_split hb)))
    (DiagonalEnriched.rhomHocolim _)

theorem actualGeometricAuxAbsolute_quasi_fin0 (h : Nonlinear (embedPotential F)) :
    Quasi ((dgAlpha hb).derived (DiagonalComparison.evaluated (embed_split hb))
      (actualGeometricAuxAbsolute_fin0 hb h)) :=
  (dgAlpha hb).derived_quasi (DiagonalComparison.evaluated (embed_split hb))
    (actualGeometricAuxAbsolute_fin0 hb h) (absoluteEnvelope_quasi hb h)
    (actualGeometricAuxCompleted_fin0 hb h).localizes

theorem actualGeometricAuxEnvelope_quasi_fin0 (h : Nonlinear (embedPotential F)) :
    Quasi ((envelopeInclusion (incl ad) (incl_inj ad)).derived
      ((dgAlpha hb).res (DiagonalComparison.evaluated (embed_split hb)))
      (actualGeometricAuxEnvelope_fin0 ad hb h)) :=
  (envelopeInclusion (incl ad) (incl_inj ad)).derived_quasi
    ((dgAlpha hb).res (DiagonalComparison.evaluated (embed_split hb)))
    (actualGeometricAuxEnvelope_fin0 ad hb h)
    (envelopeInclusion_quasi (incl ad) (incl_inj ad) (incl_quasi ad))
    (actualGeometricAuxAbsolute_fin0 hb h).localizes

theorem actualGeometricAuxBeforeSection_quasi_fin0 (h : Nonlinear (embedPotential F)) :
    Quasi (before (actualAlgebraicGeometricSectionSolution_fin0 ad hb).lift
      (actualGeometricAuxResolvedProbe_fin0 ad hb h).J) :=
  (actualGeometricAuxResolvedProbe_fin0 ad hb h).localizes
    (actualAlgebraicGeometricBar ad) (actualAlgebraicGeometricRestrictedProbe ad hb)
    (actualAlgebraicGeometricSectionSolution_fin0 ad hb).lift
    (actualAlgebraicGeometricSection_quasi_fin0 ad hb)

#print axioms actualGeometricAuxCompleted_quasi_fin0
#print axioms actualGeometricAuxAbsolute_quasi_fin0
#print axioms actualGeometricAuxEnvelope_quasi_fin0
#print axioms actualGeometricAuxBeforeSection_quasi_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
