import HigherReconstruction.HHBarCharActualGeometricAuxiliaryClassRestrictionsFin0

/-! Combine the four separately typed cohomology legs and then choose
an actual strict cycle. No concrete restriction map is re-elaborated
inside this coverage proof. -/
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

def actualGeometricAuxClassPath_fin0 (h : Nonlinear (embedPotential F)) (m : ℤ) :
    DiagonalClasses.H (endComplex (embedPotential F)) m → actualGeometricAuxBeforeH_fin0 ad hb h m :=
  actualGeometricAuxBeforeClass_fin0 ad hb h m ∘ actualGeometricAuxEnvelopeClass_fin0 ad hb h m ∘
    actualGeometricAuxAbsoluteClass_fin0 hb h m ∘ actualGeometricAuxCompletedClass_fin0 hb h m

theorem actualGeometricAuxClassPath_surj_fin0 (h : Nonlinear (embedPotential F)) (m : ℤ) :
    Function.Surjective (actualGeometricAuxClassPath_fin0 ad hb h m) :=
  (actualGeometricAuxBeforeClass_surj_fin0 ad hb h m).comp
    ((actualGeometricAuxEnvelopeClass_surj_fin0 ad hb h m).comp
      ((actualGeometricAuxAbsoluteClass_surj_fin0 hb h m).comp
        (actualGeometricAuxCompletedClass_surj_fin0 hb h m)))

theorem actualGeometricAuxClassPath_cls_fin0 (h : Nonlinear (embedPotential F))
    (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    actualGeometricAuxClassPath_fin0 ad hb h m (cls (endComplex (embedPotential F)) m x) =
    actualGeometricAuxBeforeClass_fin0 ad hb h m
      (cls (maps (actualAlgebraicGeometricRestrictedProbe ad hb)
        (actualGeometricAuxResolvedProbe_fin0 ad hb h).J) m
        (actualGeometricAuxEnvelopeCycle_fin0 ad hb h m x)) := by
  unfold actualGeometricAuxClassPath_fin0
  simp only [Function.comp_apply, actualGeometricAuxCompletedClass_cls_fin0,
    actualGeometricAuxAbsoluteClass_cls_fin0, actualGeometricAuxEnvelopeClass_cls_fin0]

theorem actualGeometricAuxBeforeCycle_cover_fin0 (h : Nonlinear (embedPotential F))
    (m : ℤ) (v : actualGeometricAuxBeforeH_fin0 ad hb h m) :
    ∃ x : cycles (endComplex (embedPotential F)) m,
      actualGeometricAuxBeforeClass_fin0 ad hb h m
        (cls (maps (actualAlgebraicGeometricRestrictedProbe ad hb)
          (actualGeometricAuxResolvedProbe_fin0 ad hb h).J) m
        (actualGeometricAuxEnvelopeCycle_fin0 ad hb h m x)) = v := by
  obtain ⟨u,hu⟩ := actualGeometricAuxClassPath_surj_fin0 ad hb h m v
  obtain ⟨x,rfl⟩ := (exacts (endComplex (embedPotential F)) m).mkQ_surjective u
  exact ⟨x,(actualGeometricAuxClassPath_cls_fin0 ad hb h m x).symm.trans hu⟩

#print axioms actualGeometricAuxClassPath_surj_fin0
#print axioms actualGeometricAuxClassPath_cls_fin0
#print axioms actualGeometricAuxBeforeCycle_cover_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
