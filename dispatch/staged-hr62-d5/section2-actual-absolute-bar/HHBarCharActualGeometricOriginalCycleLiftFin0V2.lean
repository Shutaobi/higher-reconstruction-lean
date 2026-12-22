import HigherReconstruction.HHBarCharActualGeometricPostLinearQuasiFin0
import HigherReconstruction.HHBarCharBiAlgebraicCycles

/-! An original algebraic bar cocycle admits a representative on the
same restricted geometric side, with an explicit boundary discrepancy
under its literal augmentation. This is not a comparison to R.unit. -/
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

abbrev actualAlgebraicGeometricHomComplex :=
  maps (actualAlgebraicGeometricBar ad)
    ((envelopeInclusion (incl ad) (incl_inj ad)).res
      ((dgAlpha hb).res (DiagonalComparison.evaluated (embed_split hb))))

abbrev actualAlgebraicGeometricPost :
    Chain (actualAlgebraicGeometricHomComplex ad hb) (algebraicHomComplex ad hb) :=
  postLinear (actualAlgebraicGeometricBar ad) (actualAlgebraicGeometricAug ad hb)

theorem actualAlgebraicGeometricCycle_lift_fin0 (p : ℤ) (z : (source ad).bar.cycles p) :
    ∃ w : cycles (actualAlgebraicGeometricHomComplex ad hb) (p+1),
      ∃ c : (algebraicHomComplex ad hb).X p,
        (actualAlgebraicGeometricPost ad hb).app (p+1) w.val +
          (algebraicHomComplex ad hb).d p c =
            (algebraicCycleMap ad hb p z).val := by
  let z₀ := algebraicCycleMap ad hb p z
  have hz : (algebraicHomComplex ad hb).d (p+1) z₀.val = 0 := z₀.property
  have hpost : Quasi (actualAlgebraicGeometricPost ad hb) :=
    actualAlgebraicGeometricPostLinear_quasi_fin0 ad hb
  obtain ⟨w,hw,c,hc⟩ := hpost.lift p z₀.val hz
  exact ⟨⟨w,hw⟩,c,hc⟩

#print axioms actualAlgebraicGeometricCycle_lift_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
