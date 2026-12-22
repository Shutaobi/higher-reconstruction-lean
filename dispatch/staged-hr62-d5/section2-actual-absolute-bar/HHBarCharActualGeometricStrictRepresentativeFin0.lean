import HigherReconstruction.HHBarCharActualGeometricAuxiliaryResolvedCycleCoverageFin0
import HigherReconstruction.HHBarCharActualGeometricAuxiliarySectionSquareFin0
import HigherReconstruction.HHBarCharActualBarNativePostQuasiFin0

/-! Existence of a strict original geometric representative. Cancel the
auxiliary leg on the actual finite-support bar to get equality of classes
in maps into the original probe itself. -/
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

theorem actualAlgebraicGeometricSectionStrict_represents_fin0 (h : Nonlinear (embedPotential F))
    (m : ℤ) (w : cycles (maps (actualAlgebraicGeometricBar ad)
      (actualAlgebraicGeometricRestrictedProbe ad hb)) m) :
    ∃ x : cycles (endComplex (embedPotential F)) m,
      cls (maps (actualAlgebraicGeometricBar ad) (actualAlgebraicGeometricRestrictedProbe ad hb)) m
        (actualAlgebraicGeometricSectionStrictCycle_fin0 ad hb m x) =
      cls (maps (actualAlgebraicGeometricBar ad) (actualAlgebraicGeometricRestrictedProbe ad hb)) m w := by
  let P := actualAlgebraicGeometricBar ad
  let J := actualAlgebraicGeometricRestrictedProbe ad hb
  let R := actualGeometricAuxResolvedProbe_fin0 ad hb h
  let f := postLinear P R.unit
  let s := (actualAlgebraicGeometricSectionSolution_fin0 ad hb).lift
  have hq : Quasi f := actualAlgebraicGeometricBar_postLinear_quasi_fin0 ad R.unit R.iso
  obtain ⟨x,hx⟩ := actualGeometricAuxBeforeCycle_cover_fin0 ad hb h m
    (onH f m (cls (maps P J) m w))
  refine ⟨x, (onH_bij f hq m).1 ?_⟩
  have hsq : onCycles f m (actualAlgebraicGeometricSectionStrictCycle_fin0 ad hb m x) =
      onCycles (before s R.J) m (actualGeometricAuxEnvelopeCycle_fin0 ad hb h m x) :=
    Subtype.ext (actualGeometricAuxiliarySection_square_fin0 ad hb h m x)
  calc
    _ = onH (before s R.J) m
        (cls (maps J R.J) m (actualGeometricAuxEnvelopeCycle_fin0 ad hb h m x)) := by
      rw [onH_cls,onH_cls]
      exact congrArg (cls (maps P R.J) m) hsq
    _ = _ := hx

theorem actualAlgebraicGeometricSectionStrict_boundary_fin0 (h : Nonlinear (embedPotential F))
    (p : ℤ) (w : cycles (maps (actualAlgebraicGeometricBar ad)
      (actualAlgebraicGeometricRestrictedProbe ad hb)) (p+1)) :
    ∃ x : cycles (endComplex (embedPotential F)) (p+1),
      ∃ d : (maps (actualAlgebraicGeometricBar ad) (actualAlgebraicGeometricRestrictedProbe ad hb)).X p,
        (maps (actualAlgebraicGeometricBar ad) (actualAlgebraicGeometricRestrictedProbe ad hb)).d p d =
          (actualAlgebraicGeometricSectionStrictCycle_fin0 ad hb (p+1) x).val - w.val := by
  obtain ⟨x,hx⟩ := actualAlgebraicGeometricSectionStrict_represents_fin0 ad hb h (p+1) w
  exact ⟨x, (boundary_at _).mp ((cls_eq _ _).mp hx)⟩

#print axioms actualAlgebraicGeometricSectionStrict_represents_fin0
#print axioms actualAlgebraicGeometricSectionStrict_boundary_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
